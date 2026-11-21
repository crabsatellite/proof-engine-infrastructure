from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .build_resources import LEAN_MEMORY_MIB, validate_lean_memory_cap
from .compiler_hook import ALLOW_ENV
from .definitions import definition_claim_guard_check_ids, validate_definition_registry
from .io import (
    bounded_output_tails,
    load_json,
    normalize_hash,
    project_relative,
    require_nonempty_file,
    require_binding_artifact,
    read_statement_text,
    resolve_inside,
    sha256_bytes,
    sha256_file,
    sha256_json,
    utc_now,
)
from .model import claim_index, edge_index, reachable_claims, validate_graph
from .paths import ProjectPaths
from .process_tree import run_process_tree
from .research_base import ResearchBaseSummary, validate_research_base
from .trust_policy import (
    edge_review_contract_sha256,
    independent_review_policy,
    machine_assurance,
    validate_independent_edge_review,
)


REGISTRY_PATHS = (
    "definitions",
    "references",
    "checks",
    "bindings",
    "strengths",
    "scopes",
    "resources",
    "routes",
)
SUPPORTED_CHECK_KINDS = {"certificate", "formalization", "sat", "script"}
SAT_OUTPUT_KIND_BY_OUTCOME = {
    "sat": "model",
    "unsat": "proof-certificate",
}
SEMANTIC_INTERFACE_KIND_BY_CHECK = {
    "formalization": "lean-endpoint",
    "sat": "sat-finite-instance",
}
LEAN_FQN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+$")
LEAN_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
DEFAULT_SEMANTIC_REFERENCE_KINDS = (
    "formal-library-exact",
    "machine-certificate-exact",
    "published-source-exact",
)
DEFAULT_FORBIDDEN_REFERENCE_SUFFIXES = (
    "ATTACK_NOTES.tex",
    "README.md",
    "WORK.md",
    "ledger.json",
    "status.json",
)
DEFAULT_SOURCE_TEXT_INTEGRITY_SUFFIXES = (".markdown", ".md", ".tex")
ANALYTIC_OBJECT_LAYER_DISPOSITIONS = {
    "cancelled",
    "error-open",
    "error-proved",
    "retained-open",
    "retained-proved",
}
ANALYTIC_OBJECT_OBLIGATION_STATUSES = {"open", "proved"}
ANALYTIC_OBJECT_FACTOR_OPENING_STATUSES = {"open", "proved"}
ANALYTIC_COEFFICIENT_RELATIONS = {"exact", "lower", "upper"}
ANALYTIC_COEFFICIENT_STATUSES = {"open", "proved"}
ANALYTIC_COEFFICIENT_CONSUMABILITY = {
    "diagnostic-only",
    "producer",
    "target-only",
}
ANALYTIC_LOG_BUDGET_OPERATIONS = {
    "average-saving",
    "dyadic-partition",
    "other",
    "sieve-saving",
    "target-weight",
}
ANALYTIC_LOG_BUDGET_RELATIONS = {"big-O", "little-o", "same-order"}
ANALYTIC_FILTRATION_STATUSES = {"open", "proved"}
ANALYTIC_SOURCE_REQUIREMENT_RELATIONS = {
    "exact-instance",
    "stronger-consumer",
    "proved-bridge",
}
ANALYTIC_JOINT_PREDICATE_ENCODING_MODES = {
    "disjoint-support",
    "dropped",
    "explicit-joint-filter",
    "local-factor",
}
ANALYTIC_ESTIMATE_DOMAINS = {
    "actual-remainder",
    "centered-correlation",
    "coefficient-identity",
    "density-main-term",
    "support-geometry",
}
ANALYTIC_COORDINATE_CONSUMPTION_MODES = {
    "coefficient",
    "dropped",
    "index",
    "phase",
    "support",
}
SUSPICIOUS_DEESCAPED_TEX_RE = re.compile(
    r"(?<!\\)(?:mathcal|mathfrak|mathscr|qquad|geq|leq)\b|(?<!\\)-left\s*\(|\bge\d+\s*/\s*\d+"
)


@dataclass
class CheckReceipt:
    check_id: str
    command: list[str]
    cwd: str
    started_at: str
    finished_at: str
    exit_code: int
    stdout_sha256: str
    stderr_sha256: str
    stdout_tail: str
    stderr_tail: str

    def as_json(self) -> dict[str, Any]:
        return self.__dict__.copy()

    @classmethod
    def from_json(cls, value: Any) -> CheckReceipt:
        fields: dict[str, type] = {
            "check_id": str,
            "command": list,
            "cwd": str,
            "started_at": str,
            "finished_at": str,
            "exit_code": int,
            "stdout_sha256": str,
            "stderr_sha256": str,
            "stdout_tail": str,
            "stderr_tail": str,
        }
        if not isinstance(value, dict) or any(
            not isinstance(value.get(name), expected)
            for name, expected in fields.items()
        ):
            raise ValidationError("cached check receipt is malformed")
        if isinstance(value["exit_code"], bool) or any(
            not value[name]
            for name in ("check_id", "cwd", "started_at", "finished_at")
        ):
            raise ValidationError("cached check receipt is malformed")
        if not value["command"] or not all(
            isinstance(part, str) and part for part in value["command"]
        ):
            raise ValidationError("cached check receipt command is malformed")
        normalize_hash(value["stdout_sha256"])
        normalize_hash(value["stderr_sha256"])
        return cls(**{name: value[name] for name in fields})


@dataclass
class GateReport:
    graph: dict[str, Any]
    registries: dict[str, Any]
    checks_run: list[CheckReceipt] = field(default_factory=list)
    check_dispositions: dict[str, str] = field(default_factory=dict)
    kernel_composition_by_edge: dict[str, dict[str, Any]] = field(
        default_factory=dict
    )
    policy_reduced_reasons: list[str] = field(default_factory=list)
    assurance: dict[str, Any] | None = None
    notes: list[str] = field(default_factory=list)


def run_managed_lean_foundation_probe(
    *,
    project_root: Path,
    lean_root: Path,
    source_path: Path,
    source_sha256: str,
    timeout_seconds: int,
    lakefile: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run one hash-pinned temporary query through the managed compiler guard."""

    project = project_root.resolve()
    lean = lean_root.resolve()
    source = source_path.resolve()
    try:
        lean.relative_to(project)
    except ValueError as exc:
        raise ValidationError("managed Lean foundation probe root escapes project") from exc
    try:
        source.relative_to(project)
    except ValueError:
        pass
    else:
        raise ValidationError(
            "managed Lean foundation probe source must be an isolated temporary file"
        )
    if (
        source.suffix.lower() != ".lean"
        or not source.is_file()
        or source.is_symlink()
        or not source.parent.name.startswith("proof-engine-foundation-probe-")
        or sha256_file(source) != source_sha256
        or not isinstance(timeout_seconds, int)
        or not 1 <= timeout_seconds <= 180
    ):
        raise ValidationError("managed Lean foundation probe contract is malformed")
    lake = shutil.which("lake")
    if lake is None:
        raise ValidationError("managed Lean foundation probe cannot locate project lake")
    environment = dict(os.environ)
    environment[ALLOW_ENV] = "1"
    lake_prefix = [lake]
    if lakefile is not None:
        resolved_lakefile = lakefile.resolve()
        try:
            resolved_lakefile.relative_to(project)
        except ValueError as exc:
            raise ValidationError("managed Lean probe lakefile escapes project") from exc
        if not resolved_lakefile.is_file():
            raise ValidationError("managed Lean probe lakefile is missing")
        lake_prefix.extend(["-f", str(resolved_lakefile)])
    return run_process_tree(
        [
            *lake_prefix,
            "env",
            "lean",
            "--trust=0",
            "-DwarningAsError=true",
            "-M",
            "16384",
            str(source),
        ],
        cwd=lean,
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_seconds,
        check=False,
        job_memory_limit_bytes=LEAN_MEMORY_MIB * 1024 * 1024,
    )


def _registry(path: Path, collection: str) -> tuple[dict[str, Any], dict[str, Any]]:
    payload = load_json(path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError(f"{path.name} schema_version must be 1")
    items = payload.get(collection)
    if not isinstance(items, list):
        raise ValidationError(f"{path.name}.{collection} must be an array")
    index: dict[str, Any] = {}
    seen_ids: set[str] = set()
    for number, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValidationError(f"{path.name}.{collection}[{number}] must be an object")
        item_id = item.get("id")
        if not isinstance(item_id, str) or not item_id:
            raise ValidationError(f"{path.name}.{collection}[{number}] has no id")
        if item_id in seen_ids:
            raise ValidationError(f"duplicate {collection} id: {item_id}")
        seen_ids.add(item_id)
        if collection in {"checks", "bindings", "references"}:
            status = item.get("status", "active")
            if status not in {"active", "retired"}:
                raise ValidationError(
                    f"{path.name}.{collection}[{number}].status must be active or retired"
                )
            if status == "retired":
                retirement = item.get("retirement")
                if not isinstance(retirement, dict) or not isinstance(
                    retirement.get("reason"), str
                ) or not retirement["reason"].strip():
                    raise ValidationError(
                        f"{path.name}.{collection}[{number}] retired entry requires "
                        "retirement.reason"
                    )
                continue
        index[item_id] = item
    return payload, index


def _verify_file(root: Path, item: dict[str, Any], *, label: str) -> Path:
    raw = item.get("path")
    expected = item.get("sha256")
    if not isinstance(raw, str) or not raw:
        raise ValidationError(f"{label} has no path")
    if not isinstance(expected, str):
        raise ValidationError(f"{label} has no sha256")
    path = resolve_inside(root, raw, must_exist=True)
    actual = sha256_file(path)
    if actual != normalize_hash(expected):
        raise ValidationError(
            f"{label} hash drift: {raw}; expected {expected}, got {actual}"
        )
    return path


def _load_reference_contract(
    root: Path,
    reference_id: str,
    item: dict[str, Any],
) -> dict[str, Any] | None:
    pinned = item.get("contract")
    if pinned is None:
        return None
    if not isinstance(pinned, dict):
        raise ValidationError(f"reference {reference_id}.contract is malformed")
    path = _verify_file(root, pinned, label=f"reference {reference_id} contract")
    contract = load_json(path)
    if not isinstance(contract, dict) or contract.get("schema_version") != 1:
        raise ValidationError(f"reference {reference_id} contract schema_version must be 1")
    if contract.get("reference_id") != reference_id:
        raise ValidationError(f"reference {reference_id} contract binds another reference")
    if contract.get("source_locator") != item.get("locator"):
        raise ValidationError(f"reference {reference_id} contract locator drifted")
    for field in ("theorem_id", "conclusion"):
        if not isinstance(contract.get(field), str) or not contract[field].strip():
            raise ValidationError(f"reference {reference_id} contract has no {field}")
    requirements = contract.get("requirements")
    if not isinstance(requirements, list):
        raise ValidationError(f"reference {reference_id} contract requirements must be an array")
    seen: set[str] = set()
    for number, requirement in enumerate(requirements):
        if not isinstance(requirement, dict):
            raise ValidationError(
                f"reference {reference_id} contract requirement {number} is malformed"
            )
        requirement_id = requirement.get("id")
        statement = requirement.get("statement")
        if not isinstance(requirement_id, str) or not requirement_id:
            raise ValidationError(
                f"reference {reference_id} contract requirement {number} has no id"
            )
        if requirement_id in seen:
            raise ValidationError(
                f"reference {reference_id} contract requirement ids are not unique"
            )
        if not isinstance(statement, str) or not statement.strip():
            raise ValidationError(
                f"reference {reference_id} contract requirement {requirement_id} has no statement"
            )
        seen.add(requirement_id)
    variable_roles = contract.get("variable_roles")
    if variable_roles is not None:
        if not isinstance(variable_roles, list) or not variable_roles:
            raise ValidationError(
                f"reference {reference_id} contract variable_roles must be a "
                "nonempty array"
            )
        role_ids: list[str] = []
        symbols: list[str] = []
        for number, variable_role in enumerate(variable_roles):
            if not isinstance(variable_role, dict):
                raise ValidationError(
                    f"reference {reference_id} contract variable role {number} "
                    "is malformed"
                )
            role_id = variable_role.get("id")
            symbol = variable_role.get("symbol")
            semantic_role = variable_role.get("role")
            statement = variable_role.get("statement")
            for field, value in (
                ("id", role_id),
                ("symbol", symbol),
                ("role", semantic_role),
                ("statement", statement),
            ):
                if not isinstance(value, str) or not value.strip():
                    raise ValidationError(
                        f"reference {reference_id} contract variable role {number} "
                        f"has no {field}"
                    )
            role_ids.append(role_id)
            symbols.append(symbol)
        if role_ids != sorted(set(role_ids)):
            raise ValidationError(
                f"reference {reference_id} contract variable roles must be sorted "
                "by unique id"
            )
        if len(symbols) != len(set(symbols)):
            raise ValidationError(
                f"reference {reference_id} contract variable role symbols must be "
                "unique"
            )
    return contract


def _reference_identity_policy(policy: dict[str, Any]) -> dict[str, Any]:
    raw = policy.get("reference_identity_policy", {"mode": "off"})
    if not isinstance(raw, dict):
        raise ValidationError("policy.reference_identity_policy must be an object")
    mode = raw.get("mode", "off")
    if mode not in {"off", "audit", "enforce"}:
        raise ValidationError(
            "policy.reference_identity_policy.mode must be off, audit, or enforce"
        )
    required = raw.get("required_reference_ids", [])
    if (
        not isinstance(required, list)
        or required != sorted(set(required))
        or not all(isinstance(value, str) and value for value in required)
    ):
        raise ValidationError(
            "policy.reference_identity_policy.required_reference_ids must be a "
            "sorted unique string array"
        )
    return {"mode": mode, "required_reference_ids": required}


def _pdf_literal_metadata(path: Path, field: str) -> str | None:
    """Read a simple PDF Info literal without trusting the filename.

    The identity gate deliberately supports only literal ASCII/UTF-8 Info
    strings.  A source using a hex string or an encrypted metadata stream must
    be accompanied by a project check instead of being silently guessed here.
    """

    blob = path.read_bytes()
    pattern = re.compile(
        rb"/" + re.escape(field.encode("ascii")) + rb"\s*\(((?:\\.|[^\\)])*)\)"
    )
    match = pattern.search(blob)
    if match is None:
        return None
    raw = match.group(1)
    decoded = bytearray()
    number = 0
    while number < len(raw):
        value = raw[number]
        if value != 0x5C:
            decoded.append(value)
            number += 1
            continue
        number += 1
        if number >= len(raw):
            return None
        escaped = raw[number]
        replacements = {
            ord("n"): ord("\n"),
            ord("r"): ord("\r"),
            ord("t"): ord("\t"),
            ord("b"): 8,
            ord("f"): 12,
            ord("("): ord("("),
            ord(")"): ord(")"),
            ord("\\"): ord("\\"),
        }
        if escaped in replacements:
            decoded.append(replacements[escaped])
            number += 1
            continue
        if ord("0") <= escaped <= ord("7"):
            end = number
            while end < min(number + 3, len(raw)) and ord("0") <= raw[end] <= ord("7"):
                end += 1
            decoded.append(int(raw[number:end], 8))
            number = end
            continue
        decoded.append(escaped)
        number += 1
    try:
        return decoded.decode("utf-8")
    except UnicodeDecodeError:
        return decoded.decode("latin-1")


def _pdf_page_count(path: Path) -> int | None:
    blob = path.read_bytes()
    counts = [
        int(match.group(1))
        for match in re.finditer(
            rb"/Type\s*/Pages\b(?:(?!endobj).){0,4096}?/Count\s+(\d+)",
            blob,
            flags=re.DOTALL,
        )
    ]
    return max(counts) if counts else None


def _validate_reference_document_identity(
    reference_id: str,
    item: dict[str, Any],
    path: Path,
) -> None:
    identity = item.get("document_identity")
    if not isinstance(identity, dict):
        raise ValidationError(
            f"reference {reference_id}.document_identity must be an object"
        )
    title = identity.get("title")
    author = identity.get("author")
    publication = identity.get("publication")
    page_count = identity.get("page_count")
    if not isinstance(title, str) or not title.strip():
        raise ValidationError(f"reference {reference_id} identity has no title")
    if not isinstance(author, str) or not author.strip():
        raise ValidationError(f"reference {reference_id} identity has no author")
    if not isinstance(publication, str) or not publication.strip():
        raise ValidationError(f"reference {reference_id} identity has no publication")
    if (
        not isinstance(page_count, int)
        or isinstance(page_count, bool)
        or page_count < 1
    ):
        raise ValidationError(
            f"reference {reference_id} identity page_count must be positive"
        )
    if path.suffix.lower() != ".pdf":
        raise ValidationError(
            f"reference {reference_id} document identity currently requires a PDF"
        )
    actual_title = _pdf_literal_metadata(path, "Title")
    actual_author = _pdf_literal_metadata(path, "Author")
    actual_page_count = _pdf_page_count(path)
    if actual_title != title:
        raise ValidationError(
            f"reference {reference_id} PDF title mismatch: expected {title!r}, "
            f"got {actual_title!r}"
        )
    if actual_author != author:
        raise ValidationError(
            f"reference {reference_id} PDF author mismatch: expected {author!r}, "
            f"got {actual_author!r}"
        )
    if actual_page_count != page_count:
        raise ValidationError(
            f"reference {reference_id} PDF page-count mismatch: expected "
            f"{page_count}, got {actual_page_count}"
        )
    locators = identity.get("theorem_locators")
    if not isinstance(locators, list) or not locators:
        raise ValidationError(
            f"reference {reference_id} identity theorem_locators must be nonempty"
        )
    locator_ids: list[str] = []
    for number, locator in enumerate(locators):
        if not isinstance(locator, dict):
            raise ValidationError(
                f"reference {reference_id} theorem locator {number} is malformed"
            )
        theorem_id = locator.get("theorem_id")
        statement = locator.get("statement")
        printed_pages = locator.get("printed_pages")
        if not isinstance(theorem_id, str) or not theorem_id:
            raise ValidationError(
                f"reference {reference_id} theorem locator {number} has no theorem_id"
            )
        locator_ids.append(theorem_id)
        if not isinstance(statement, str) or not statement.strip():
            raise ValidationError(
                f"reference {reference_id} theorem locator {theorem_id} has no statement"
            )
        if (
            not isinstance(printed_pages, list)
            or not printed_pages
            or printed_pages != sorted(set(printed_pages))
            or not all(
                isinstance(value, int) and not isinstance(value, bool) and value > 0
                for value in printed_pages
            )
        ):
            raise ValidationError(
                f"reference {reference_id} theorem locator {theorem_id} "
                "printed_pages must be a sorted unique positive-integer array"
            )
        check_ids = locator.get("identity_check_ids")
        if (
            not isinstance(check_ids, list)
            or not check_ids
            or check_ids != sorted(set(check_ids))
            or not all(isinstance(value, str) and value for value in check_ids)
        ):
            raise ValidationError(
                f"reference {reference_id} theorem locator {theorem_id} "
                "identity_check_ids must be a sorted unique nonempty string array"
            )
    if locator_ids != sorted(set(locator_ids)):
        raise ValidationError(
            f"reference {reference_id} theorem locators must be sorted by unique theorem_id"
        )


def _verify_references(
    root: Path,
    items: dict[str, dict[str, Any]],
    policy: dict[str, Any] | None = None,
) -> dict[str, dict[str, Any]]:
    effective_policy = policy or {}
    identity_policy = _reference_identity_policy(effective_policy)
    missing_identity_references = sorted(
        set(identity_policy["required_reference_ids"]) - set(items)
    )
    if missing_identity_references:
        raise ValidationError(
            "reference identity policy references unknown references: "
            + ", ".join(missing_identity_references)
        )
    contracts: dict[str, dict[str, Any]] = {}
    for reference_id, item in items.items():
        path = _verify_file(root, item, label=f"reference {reference_id}")
        _validate_source_text_integrity(
            root,
            path,
            label=f"reference {reference_id}",
            policy=effective_policy,
        )
        if not isinstance(item.get("kind"), str) or not item["kind"]:
            raise ValidationError(f"reference {reference_id} has no kind")
        if not isinstance(item.get("locator"), str) or not item["locator"].strip():
            raise ValidationError(f"reference {reference_id} has no locator")
        identity_required = (
            identity_policy["mode"] == "enforce"
            and reference_id in identity_policy["required_reference_ids"]
        )
        if identity_required and item.get("document_identity") is None:
            raise ValidationError(
                f"reference {reference_id} has no fail-closed document identity"
            )
        if item.get("document_identity") is not None:
            _validate_reference_document_identity(reference_id, item, path)
        taint = item.get("declared_taint", [])
        if not isinstance(taint, list) or not all(
            isinstance(value, str) and value for value in taint
        ):
            raise ValidationError(f"reference {reference_id}.declared_taint is malformed")
        if taint != sorted(set(taint)):
            raise ValidationError(
                f"reference {reference_id}.declared_taint must be sorted and unique"
            )
        anchors = item.get("anchors", [])
        if not isinstance(anchors, list):
            raise ValidationError(f"reference {reference_id}.anchors must be an array")
        text: str | None = None
        for number, anchor in enumerate(anchors):
            if not isinstance(anchor, dict) or not isinstance(anchor.get("text"), str):
                raise ValidationError(f"reference {reference_id} anchor {number} is malformed")
            if text is None:
                try:
                    text = path.read_text(
                        encoding=item.get("encoding", "utf-8")
                    )
                except UnicodeDecodeError as exc:
                    raise ValidationError(
                        f"reference {reference_id} is binary but declares "
                        "text anchors; repin the binary snapshot without "
                        "anchors and pin its exact source extract separately"
                    ) from exc
            count = text.count(anchor["text"])
            minimum = int(anchor.get("min_count", 1))
            maximum = int(anchor.get("max_count", minimum))
            if not minimum <= count <= maximum:
                raise ValidationError(
                    f"reference {reference_id} anchor count {count} is outside "
                    f"[{minimum}, {maximum}]"
                )
        line_slice = item.get("line_slice")
        if line_slice is not None:
            if not isinstance(line_slice, dict):
                raise ValidationError(f"reference {reference_id}.line_slice is malformed")
            if text is None:
                try:
                    text = path.read_text(
                        encoding=item.get("encoding", "utf-8")
                    )
                except UnicodeDecodeError as exc:
                    raise ValidationError(
                        f"reference {reference_id} is binary but declares a "
                        "text line slice"
                    ) from exc
            lines = text.splitlines(keepends=True)
            start = int(line_slice.get("start", 0))
            end = int(line_slice.get("end", 0))
            if start < 1 or end < start or end > len(lines):
                raise ValidationError(f"reference {reference_id} line slice is out of range")
            actual = sha256_bytes("".join(lines[start - 1 : end]).encode("utf-8"))
            expected = normalize_hash(str(line_slice.get("sha256", "")))
            if actual != expected:
                raise ValidationError(f"reference {reference_id} line slice drifted")
        contract = _load_reference_contract(root, reference_id, item)
        if contract is not None:
            contracts[reference_id] = contract
    return contracts


def _validate_reference_identity_checks(
    references: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> None:
    configured = _reference_identity_policy(policy)
    if configured["mode"] == "off":
        return
    selected = {
        reference_id
        for reference_id, item in references.items()
        if item.get("document_identity") is not None
    }
    if configured["mode"] == "enforce":
        selected.update(configured["required_reference_ids"])
    for reference_id in sorted(selected):
        reference = references.get(reference_id)
        if reference is None:
            continue
        identity = reference.get("document_identity")
        if not isinstance(identity, dict):
            continue
        reference_pin = (
            str(reference.get("path", "")),
            normalize_hash(str(reference.get("sha256", ""))),
        )
        for locator in identity.get("theorem_locators", []):
            theorem_id = locator["theorem_id"]
            for check_id in locator["identity_check_ids"]:
                check = checks.get(check_id)
                if check is None:
                    raise ValidationError(
                        f"reference {reference_id} theorem locator {theorem_id} "
                        f"references unknown identity check {check_id}"
                    )
                input_pins = {
                    (
                        str(input_item.get("path", "")),
                        normalize_hash(str(input_item.get("sha256", ""))),
                    )
                    for input_item in check.get("inputs", [])
                    if isinstance(input_item, dict)
                }
                if reference_pin not in input_pins:
                    raise ValidationError(
                        f"reference {reference_id} theorem locator {theorem_id} "
                        f"identity check {check_id} does not pin the exact PDF"
                    )


def _source_text_integrity_policy(policy: dict[str, Any]) -> dict[str, Any]:
    raw = policy.get("source_text_integrity_policy", {"mode": "off"})
    if not isinstance(raw, dict):
        raise ValidationError("policy.source_text_integrity_policy must be an object")
    mode = raw.get("mode", "off")
    if mode not in {"off", "enforce"}:
        raise ValidationError(
            "policy.source_text_integrity_policy.mode must be off or enforce"
        )
    suffixes = raw.get("suffixes", list(DEFAULT_SOURCE_TEXT_INTEGRITY_SUFFIXES))
    excluded_paths = raw.get("excluded_paths", [])
    if (
        not isinstance(suffixes, list)
        or not suffixes
        or suffixes != sorted(set(suffixes))
        or not all(isinstance(value, str) and value.startswith(".") for value in suffixes)
    ):
        raise ValidationError(
            "policy.source_text_integrity_policy.suffixes must be a sorted unique "
            "nonempty suffix array"
        )
    if (
        not isinstance(excluded_paths, list)
        or excluded_paths != sorted(set(excluded_paths))
        or not all(isinstance(value, str) and value for value in excluded_paths)
    ):
        raise ValidationError(
            "policy.source_text_integrity_policy.excluded_paths must be a sorted "
            "unique path array"
        )
    forbid_tabs = raw.get("forbid_tabs", True)
    forbid_suspicious_tex_escapes = raw.get("forbid_suspicious_tex_escapes", False)
    if not isinstance(forbid_tabs, bool) or not isinstance(
        forbid_suspicious_tex_escapes, bool
    ):
        raise ValidationError(
            "policy.source_text_integrity_policy boolean fields are malformed"
        )
    return {
        "mode": mode,
        "suffixes": {value.lower() for value in suffixes},
        "excluded_paths": {
            value.replace("\\", "/").strip("/") for value in excluded_paths
        },
        "forbid_tabs": forbid_tabs,
        "forbid_suspicious_tex_escapes": forbid_suspicious_tex_escapes,
    }


def _validate_source_text_integrity(
    root: Path,
    path: Path,
    *,
    label: str,
    policy: dict[str, Any],
) -> None:
    integrity = _source_text_integrity_policy(policy)
    if integrity["mode"] == "off" or path.suffix.lower() not in integrity["suffixes"]:
        return
    relative = project_relative(root, path).replace("\\", "/")
    if relative in integrity["excluded_paths"]:
        return
    blob = path.read_bytes()
    issues: list[str] = []
    forbidden_offsets = [
        number
        for number, value in enumerate(blob)
        if value == 0
        or value in {11, 12, 127}
        or 1 <= value <= 8
        or 14 <= value <= 31
    ]
    standalone_carriage_returns = [
        number
        for number, value in enumerate(blob)
        if value == 13 and (number + 1 == len(blob) or blob[number + 1] != 10)
    ]
    tab_offsets = [number for number, value in enumerate(blob) if value == 9]
    if forbidden_offsets:
        issues.append(
            "forbidden control bytes at offsets "
            + ",".join(str(value) for value in forbidden_offsets[:8])
        )
    if standalone_carriage_returns:
        issues.append(
            "standalone carriage returns at offsets "
            + ",".join(str(value) for value in standalone_carriage_returns[:8])
        )
    if integrity["forbid_tabs"] and tab_offsets:
        issues.append(
            "tab bytes at offsets " + ",".join(str(value) for value in tab_offsets[:8])
        )
    text: str | None = None
    try:
        text = blob.decode("utf-8")
    except UnicodeDecodeError as exc:
        issues.append(f"invalid UTF-8 at offset {exc.start}")
    if (
        text is not None
        and integrity["forbid_suspicious_tex_escapes"]
        and (match := SUSPICIOUS_DEESCAPED_TEX_RE.search(text)) is not None
    ):
        issues.append(
            "suspicious de-escaped TeX token " + repr(match.group(0))
        )
    if issues:
        raise ValidationError(
            f"{label} source-text integrity failed for {relative}: " + "; ".join(issues)
        )


def _check_inputs(
    root: Path,
    check_id: str,
    item: dict[str, Any],
    policy: dict[str, Any],
) -> None:
    inputs = item.get("inputs")
    if not isinstance(inputs, list) or not inputs:
        raise ValidationError(f"check {check_id} must pin at least one input")
    for number, input_item in enumerate(inputs):
        if not isinstance(input_item, dict):
            raise ValidationError(f"check {check_id} input {number} is malformed")
        path = _verify_file(root, input_item, label=f"check {check_id} input {number}")
        _validate_source_text_integrity(
            root,
            path,
            label=f"check {check_id} input {number}",
            policy=policy,
        )
        relative = project_relative(root, path).replace("\\", "/")
        forbidden_prefixes = policy.get("forbidden_input_prefixes", [])
        if not isinstance(forbidden_prefixes, list) or not all(
            isinstance(value, str) and value for value in forbidden_prefixes
        ):
            raise ValidationError("policy.forbidden_input_prefixes must be a string array")
        for prefix in forbidden_prefixes:
            normalized = prefix.replace("\\", "/").strip("/")
            if relative == normalized or relative.startswith(normalized + "/"):
                raise ValidationError(
                    f"check {check_id} input {number} is forbidden by policy: {relative}"
                )
        forbidden = input_item.get("forbidden_tokens", [])
        if not isinstance(forbidden, list) or not all(isinstance(x, str) for x in forbidden):
            raise ValidationError(f"check {check_id} input {number} forbidden_tokens malformed")
        required = input_item.get("required_tokens", [])
        if (
            not isinstance(required, list)
            or required != sorted(set(required))
            or not all(isinstance(value, str) and value for value in required)
        ):
            raise ValidationError(
                f"check {check_id} input {number} required_tokens must be a sorted "
                "unique nonempty-string array"
            )
        if required:
            if path.suffix.lower() in {".olean", ".ilean"}:
                raise ValidationError(
                    f"check {check_id} input {number} cannot apply required_tokens "
                    "to a binary Lean artifact"
                )
            text = path.read_text(encoding=input_item.get("encoding", "utf-8"))
            missing = [token for token in required if token not in text]
            if missing:
                raise ValidationError(
                    f"check {check_id} input {number} is missing required tokens: "
                    + ", ".join(missing)
                )
        # ``forbidden_tokens`` is a source-integrity policy, not a prose word
        # filter. Gate manifests and WORKCARD/review documents are declarative
        # governance inputs: they remain SHA-pinned and are validated by the
        # manifest/semantic contract machinery, but ordinary review prose such
        # as "premise, axiom, surrogate" is not a Lean declaration. Preserve
        # the historical strict substring scan for every unknown or executable
        # extension; only explicit declarative formats and SHA-pinned Lean
        # binary artifacts are exempt. ``.olean``/``.ilean`` cannot contain
        # source declarations and must never be decoded as UTF-8; their exact
        # bytes remain covered by the mandatory input hash above.
        non_source_token_scan_suffixes = {
            ".json",
            ".md",
            ".markdown",
            ".olean",
            ".ilean",
        }
        if forbidden and path.suffix.lower() not in non_source_token_scan_suffixes:
            text = path.read_text(encoding=input_item.get("encoding", "utf-8"))
            hits: list[str] = []
            for token in forbidden:
                if path.suffix.lower() == ".lean" and token == "axiom":
                    # A positive kernel audit uses ``#print axioms``.  Match
                    # actual Lean axiom declarations rather than rejecting the
                    # audit command merely because it contains that substring.
                    if re.search(r"(?m)^\s*(?:private\s+)?axiom\b", text):
                        hits.append(token)
                elif token in text:
                    hits.append(token)
            if hits:
                raise ValidationError(
                    f"check {check_id} input {number} contains forbidden tokens: "
                    + ", ".join(hits)
                )


def _analytic_sorted_unique_strings(value: Any, *, label: str) -> list[str]:
    if (
        not isinstance(value, list)
        or value != sorted(set(value))
        or not all(isinstance(item, str) and item for item in value)
    ):
        raise ValidationError(f"{label} must be a sorted unique nonempty-string array")
    return value


def _analytic_object_contract_policy(policy: dict[str, Any]) -> dict[str, Any]:
    raw = policy.get("analytic_object_contract_policy", {"mode": "off"})
    if not isinstance(raw, dict):
        raise ValidationError("policy.analytic_object_contract_policy must be an object")
    mode = raw.get("mode", "off")
    if mode not in {"off", "audit", "enforce"}:
        raise ValidationError(
            "policy.analytic_object_contract_policy.mode must be off, audit, or enforce"
        )
    required_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_check_ids", []),
        label="policy.analytic_object_contract_policy.required_check_ids",
    )
    required_edge_ids = _analytic_sorted_unique_strings(
        raw.get("required_edge_ids", []),
        label="policy.analytic_object_contract_policy.required_edge_ids",
    )
    required_reference_consumption_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_reference_consumption_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_reference_consumption_check_ids"
        ),
    )
    required_log_budget_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_log_budget_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_log_budget_check_ids"
        ),
    )
    required_filtration_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_filtration_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_filtration_check_ids"
        ),
    )
    required_reference_hypothesis_mapping_check_ids = (
        _analytic_sorted_unique_strings(
            raw.get("required_reference_hypothesis_mapping_check_ids", []),
            label=(
                "policy.analytic_object_contract_policy."
                "required_reference_hypothesis_mapping_check_ids"
            ),
        )
    )
    required_reference_variable_role_mapping_check_ids = (
        _analytic_sorted_unique_strings(
            raw.get("required_reference_variable_role_mapping_check_ids", []),
            label=(
                "policy.analytic_object_contract_policy."
                "required_reference_variable_role_mapping_check_ids"
            ),
        )
    )
    required_joint_predicate_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_joint_predicate_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_joint_predicate_check_ids"
        ),
    )
    required_estimate_domain_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_estimate_domain_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_estimate_domain_check_ids"
        ),
    )
    required_coordinate_consumption_check_ids = _analytic_sorted_unique_strings(
        raw.get("required_coordinate_consumption_check_ids", []),
        label=(
            "policy.analytic_object_contract_policy."
            "required_coordinate_consumption_check_ids"
        ),
    )
    promoted_edge_statuses = _analytic_sorted_unique_strings(
        raw.get("promoted_edge_statuses", ["candidate", "earned"]),
        label="policy.analytic_object_contract_policy.promoted_edge_statuses",
    )
    if not set(promoted_edge_statuses) <= {"active", "candidate", "earned"}:
        raise ValidationError(
            "policy.analytic_object_contract_policy.promoted_edge_statuses contains "
            "an unsupported status"
        )
    principal_count = raw.get("required_principal_count")
    if principal_count is not None and (
        not isinstance(principal_count, int)
        or isinstance(principal_count, bool)
        or principal_count < 1
    ):
        raise ValidationError(
            "policy.analytic_object_contract_policy.required_principal_count must "
            "be a positive integer"
        )
    require_coefficient_claims = raw.get("require_coefficient_claims", False)
    if not isinstance(require_coefficient_claims, bool):
        raise ValidationError(
            "policy.analytic_object_contract_policy.require_coefficient_claims "
            "must be boolean"
        )
    return {
        "mode": mode,
        "required_check_ids": required_check_ids,
        "required_edge_ids": required_edge_ids,
        "required_reference_consumption_check_ids": (
            required_reference_consumption_check_ids
        ),
        "required_log_budget_check_ids": required_log_budget_check_ids,
        "required_filtration_check_ids": required_filtration_check_ids,
        "required_reference_hypothesis_mapping_check_ids": (
            required_reference_hypothesis_mapping_check_ids
        ),
        "required_reference_variable_role_mapping_check_ids": (
            required_reference_variable_role_mapping_check_ids
        ),
        "required_joint_predicate_check_ids": required_joint_predicate_check_ids,
        "required_estimate_domain_check_ids": required_estimate_domain_check_ids,
        "required_coordinate_consumption_check_ids": (
            required_coordinate_consumption_check_ids
        ),
        "promoted_edge_statuses": promoted_edge_statuses,
        "required_principal_count": principal_count,
        "require_coefficient_claims": require_coefficient_claims,
    }


def _canonical_analytic_fraction(value: Any, *, label: str) -> Fraction:
    try:
        parsed = Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValidationError(f"{label} has an invalid rational exponent") from exc
    if not isinstance(value, str) or str(parsed) != value:
        raise ValidationError(f"{label} must be a canonical rational string")
    return parsed


def _validate_asymptotic_log_budget(
    check_id: str,
    manifest: dict[str, Any],
    budget: Any,
) -> dict[str, Any]:
    if not isinstance(budget, dict):
        raise ValidationError(
            f"check {check_id} analytic asymptotic_log_budget is malformed"
        )
    if budget.get("object_id") != manifest["object_id"]:
        raise ValidationError(
            f"check {check_id} analytic log budget changes the contracted object"
        )
    for field in ("variable", "normalizer"):
        if not isinstance(budget.get(field), str) or not budget[field]:
            raise ValidationError(
                f"check {check_id} analytic log budget {field} must be nonempty"
            )
    base = budget.get("base_mass")
    if not isinstance(base, dict):
        raise ValidationError(
            f"check {check_id} analytic log budget base_mass is malformed"
        )
    base_object_id = base.get("object_id")
    if base_object_id != manifest["object_id"]:
        raise ValidationError(
            f"check {check_id} analytic log budget base mass changes the object"
        )
    base_carrier = base.get("carrier")
    if not isinstance(base_carrier, str) or not base_carrier:
        raise ValidationError(
            f"check {check_id} analytic log budget base carrier must be nonempty"
        )
    exponent = _canonical_analytic_fraction(
        base.get("log_exponent"),
        label=f"check {check_id} analytic log budget base_mass.log_exponent",
    )
    base_status = base.get("status")
    if base_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
        raise ValidationError(
            f"check {check_id} analytic log budget base mass has invalid status"
        )
    base_evidence = _analytic_sorted_unique_strings(
        base.get("evidence_check_ids", []),
        label=(
            f"check {check_id} analytic log budget base mass evidence_check_ids"
        ),
    )
    _analytic_sorted_unique_strings(
        base.get("source_reference_ids", []),
        label=(
            f"check {check_id} analytic log budget base mass source_reference_ids"
        ),
    )
    if not isinstance(base.get("provenance"), str) or not base["provenance"]:
        raise ValidationError(
            f"check {check_id} analytic log budget base mass has no provenance"
        )
    if base_status == "proved" and not base_evidence:
        raise ValidationError(
            f"check {check_id} analytic log budget claims a proved base mass "
            "without evidence"
        )

    steps = budget.get("steps")
    if not isinstance(steps, list) or not steps:
        raise ValidationError(
            f"check {check_id} analytic log budget steps must be nonempty"
        )
    step_ids: list[str] = []
    current_carrier = base_carrier
    open_steps: list[str] = []
    for number, step in enumerate(steps):
        if not isinstance(step, dict):
            raise ValidationError(
                f"check {check_id} analytic log budget step {number} is malformed"
            )
        step_id = step.get("id")
        if not isinstance(step_id, str) or not step_id:
            raise ValidationError(
                f"check {check_id} analytic log budget step {number} has no id"
            )
        step_ids.append(step_id)
        if step.get("object_id") != manifest["object_id"]:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} changes the object"
            )
        if step.get("operation") not in ANALYTIC_LOG_BUDGET_OPERATIONS:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} has invalid operation"
            )
        carrier_before = step.get("carrier_before")
        carrier_after = step.get("carrier_after")
        if carrier_before != current_carrier:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} breaks the "
                "exact carrier chain"
            )
        if not isinstance(carrier_after, str) or not carrier_after:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} has no carrier_after"
            )
        current_carrier = carrier_after
        exponent += _canonical_analytic_fraction(
            step.get("log_exponent_delta"),
            label=(
                f"check {check_id} analytic log budget step {step_id} "
                "log_exponent_delta"
            ),
        )
        status = step.get("status")
        if status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} has invalid status"
            )
        if status == "open":
            open_steps.append(step_id)
        evidence = _analytic_sorted_unique_strings(
            step.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic log budget step {step_id} evidence_check_ids"
            ),
        )
        _analytic_sorted_unique_strings(
            step.get("source_reference_ids", []),
            label=(
                f"check {check_id} analytic log budget step {step_id} source_reference_ids"
            ),
        )
        if not isinstance(step.get("provenance"), str) or not step["provenance"]:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} has no provenance"
            )
        if status == "proved" and not evidence:
            raise ValidationError(
                f"check {check_id} analytic log budget step {step_id} is proved "
                "without evidence"
            )
    if step_ids != sorted(set(step_ids)):
        raise ValidationError(
            f"check {check_id} analytic log budget steps must be sorted by unique id"
        )

    endpoint = budget.get("endpoint")
    if not isinstance(endpoint, dict):
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint is malformed"
        )
    if endpoint.get("object_id") != manifest["object_id"]:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint changes the object"
        )
    if endpoint.get("carrier") != current_carrier:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint breaks the carrier chain"
        )
    claimed = _canonical_analytic_fraction(
        endpoint.get("claimed_log_exponent"),
        label=(
            f"check {check_id} analytic log budget endpoint.claimed_log_exponent"
        ),
    )
    if claimed != exponent:
        raise ValidationError(
            f"check {check_id} analytic log budget arithmetic mismatch: derived "
            f"{exponent}, claimed {claimed}"
        )
    benchmark = _canonical_analytic_fraction(
        endpoint.get("benchmark_log_exponent"),
        label=(
            f"check {check_id} analytic log budget endpoint.benchmark_log_exponent"
        ),
    )
    relation = endpoint.get("relation")
    if relation not in ANALYTIC_LOG_BUDGET_RELATIONS:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint has invalid relation"
        )
    relation_holds = (
        (relation == "little-o" and claimed < benchmark)
        or (relation == "big-O" and claimed <= benchmark)
        or (relation == "same-order" and claimed == benchmark)
    )
    if not relation_holds:
        raise ValidationError(
            f"check {check_id} analytic log budget does not earn its {relation} "
            "endpoint comparison"
        )
    endpoint_status = endpoint.get("status")
    if endpoint_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint has invalid status"
        )
    endpoint_evidence = _analytic_sorted_unique_strings(
        endpoint.get("evidence_check_ids", []),
        label=(
            f"check {check_id} analytic log budget endpoint evidence_check_ids"
        ),
    )
    if not isinstance(endpoint.get("provenance"), str) or not endpoint["provenance"]:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint has no provenance"
        )
    if endpoint_status == "proved" and not endpoint_evidence:
        raise ValidationError(
            f"check {check_id} analytic log budget endpoint is proved without evidence"
        )
    if manifest["closure_claim"] and (
        base_status != "proved" or open_steps or endpoint_status != "proved"
    ):
        open_rows = (["base-mass"] if base_status == "open" else []) + open_steps
        if endpoint_status == "open":
            open_rows.append("endpoint-comparison")
        raise ValidationError(
            f"check {check_id} claims closure with open analytic log budget rows: "
            + ", ".join(open_rows)
        )
    return budget


def _analytic_object_contract(
    root: Path,
    check_id: str,
    item: dict[str, Any],
) -> dict[str, Any] | None:
    pin = item.get("analytic_object_contract")
    if pin is None:
        return None
    if not isinstance(pin, dict):
        raise ValidationError(f"check {check_id}.analytic_object_contract is malformed")
    path = _verify_file(root, pin, label=f"check {check_id} analytic object contract")
    input_pins = {
        _pin_identity(input_item)
        for input_item in item.get("inputs", [])
        if isinstance(input_item, dict)
    }
    if _pin_identity(pin) not in input_pins:
        raise ValidationError(
            f"check {check_id} does not pin its analytic object contract as an input"
        )
    manifest = load_json(path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValidationError(
            f"check {check_id} analytic object contract schema_version must be 1"
        )
    if manifest.get("check_id") != check_id:
        raise ValidationError(
            f"check {check_id} analytic object contract check_id does not match"
        )
    for field in ("object_id", "exact_target"):
        if not isinstance(manifest.get(field), str) or not manifest[field]:
            raise ValidationError(
                f"check {check_id} analytic object contract {field} must be nonempty"
            )
    closure_claim = manifest.get("closure_claim")
    if not isinstance(closure_claim, bool):
        raise ValidationError(
            f"check {check_id} analytic object contract closure_claim must be boolean"
        )
    for field in ("principal_count", "analytic_field_count"):
        value = manifest.get(field)
        if not isinstance(value, int) or isinstance(value, bool) or value < 0:
            raise ValidationError(
                f"check {check_id} analytic object contract {field} must be a "
                "nonnegative integer"
            )
    if manifest["principal_count"] < 1:
        raise ValidationError(
            f"check {check_id} analytic object contract principal_count must be positive"
        )
    if manifest.get("field_count_implies_modulus_capacity") is not False:
        raise ValidationError(
            f"check {check_id} analytic object contract must set "
            "field_count_implies_modulus_capacity=false"
        )

    log_budget_raw = manifest.get("asymptotic_log_budget")
    if log_budget_raw is not None:
        _validate_asymptotic_log_budget(check_id, manifest, log_budget_raw)

    coefficient_claims_raw = manifest.get("coefficient_claims", [])
    if not isinstance(coefficient_claims_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object coefficient_claims must be an array"
        )
    coefficient_claims: dict[str, dict[str, Any]] = {}
    for number, claim in enumerate(coefficient_claims_raw):
        if not isinstance(claim, dict):
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {number} is malformed"
            )
        claim_id = claim.get("id")
        if not isinstance(claim_id, str) or not claim_id:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {number} has no id"
            )
        if claim_id in coefficient_claims:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim ids must be unique"
            )
        coefficient = claim.get("coefficient")
        try:
            parsed_coefficient = Fraction(coefficient)
        except (TypeError, ValueError, ZeroDivisionError) as exc:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} has an "
                "invalid rational coefficient"
            ) from exc
        if not isinstance(coefficient, str) or str(parsed_coefficient) != coefficient:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} coefficient "
                "must be a canonical rational string"
            )
        relation = claim.get("relation")
        if relation not in ANALYTIC_COEFFICIENT_RELATIONS:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} has an "
                "invalid relation"
            )
        status = claim.get("status")
        if status not in ANALYTIC_COEFFICIENT_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} has an "
                "invalid status"
            )
        consumability = claim.get("consumability")
        if consumability not in ANALYTIC_COEFFICIENT_CONSUMABILITY:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} has invalid "
                "consumability"
            )
        if claim.get("object_id") != manifest["object_id"]:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} changes "
                "the contracted object"
            )
        normalizer = claim.get("normalizer")
        if not isinstance(normalizer, str) or not normalizer:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} normalizer "
                "must be nonempty"
            )
        if claim.get("principal_count") != manifest["principal_count"]:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} changes "
                "the principal count"
            )
        if not isinstance(claim.get("required_for_endpoint"), bool):
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} "
                "required_for_endpoint must be boolean"
            )
        provenance = claim.get("provenance")
        if not isinstance(provenance, str) or not provenance:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} provenance "
                "must be nonempty"
            )
        _analytic_sorted_unique_strings(
            claim.get("source_reference_ids", []),
            label=(
                f"check {check_id} analytic coefficient claim {claim_id} "
                "source_reference_ids"
            ),
        )
        evidence = _analytic_sorted_unique_strings(
            claim.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic coefficient claim {claim_id} "
                "evidence_check_ids"
            ),
        )
        if status == "proved" and consumability == "producer" and not evidence:
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} is a proved "
                "producer without evidence checks"
            )
        if status == "open" and consumability == "producer":
            raise ValidationError(
                f"check {check_id} analytic coefficient claim {claim_id} promotes an "
                "open coefficient target to a producer"
            )
        coefficient_claims[claim_id] = claim
    if list(coefficient_claims) != sorted(coefficient_claims):
        raise ValidationError(
            f"check {check_id} analytic coefficient claims must be sorted by id"
        )

    domain = manifest.get("source_slot_domain")
    if (
        not isinstance(domain, list)
        or domain != sorted(set(domain))
        or not domain
        or not all(
            isinstance(value, int) and not isinstance(value, bool) and value >= 0
            for value in domain
        )
    ):
        raise ValidationError(
            f"check {check_id} analytic object contract source_slot_domain must be a "
            "sorted unique nonnegative-integer array"
        )

    modulus = manifest.get("modulus_capacity")
    if not isinstance(modulus, dict):
        raise ValidationError(
            f"check {check_id} analytic object contract modulus_capacity is malformed"
        )
    modulus_status = modulus.get("status")
    if modulus_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
        raise ValidationError(
            f"check {check_id} analytic object contract modulus capacity status is invalid"
        )
    if not isinstance(modulus.get("statement"), str) or not modulus["statement"]:
        raise ValidationError(
            f"check {check_id} analytic object contract modulus capacity statement "
            "must be nonempty"
        )
    modulus_evidence = _analytic_sorted_unique_strings(
        modulus.get("evidence_check_ids", []),
        label=f"check {check_id} analytic object contract modulus evidence_check_ids",
    )
    if modulus_status == "proved" and not modulus_evidence:
        raise ValidationError(
            f"check {check_id} claims proved modulus capacity without evidence checks"
        )

    obligations_raw = manifest.get("obligations")
    if not isinstance(obligations_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object contract obligations must be an array"
        )
    obligations: dict[str, dict[str, Any]] = {}
    for number, obligation in enumerate(obligations_raw):
        if not isinstance(obligation, dict):
            raise ValidationError(
                f"check {check_id} analytic object obligation {number} is malformed"
            )
        obligation_id = obligation.get("id")
        if not isinstance(obligation_id, str) or not obligation_id:
            raise ValidationError(
                f"check {check_id} analytic object obligation {number} has no id"
            )
        if obligation_id in obligations:
            raise ValidationError(
                f"check {check_id} analytic object obligation ids must be unique"
            )
        status = obligation.get("status")
        if status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic object obligation {obligation_id} "
                "has invalid status"
            )
        if not isinstance(obligation.get("required_for_endpoint"), bool):
            raise ValidationError(
                f"check {check_id} analytic object obligation {obligation_id} "
                "required_for_endpoint must be boolean"
            )
        if not isinstance(obligation.get("kind"), str) or not obligation["kind"]:
            raise ValidationError(
                f"check {check_id} analytic object obligation {obligation_id} kind "
                "must be nonempty"
            )
        layer_counts = obligation.get("layer_slot_counts")
        if (
            not isinstance(layer_counts, list)
            or layer_counts != sorted(set(layer_counts))
            or not all(value in domain for value in layer_counts)
        ):
            raise ValidationError(
                f"check {check_id} analytic object obligation {obligation_id} has "
                "invalid layer_slot_counts"
            )
        evidence = _analytic_sorted_unique_strings(
            obligation.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic object obligation {obligation_id} "
                "evidence_check_ids"
            ),
        )
        if status == "proved" and not evidence:
            raise ValidationError(
                f"check {check_id} analytic object obligation {obligation_id} is "
                "proved without evidence checks"
            )
        obligations[obligation_id] = obligation
    if list(obligations) != sorted(obligations):
        raise ValidationError(
            f"check {check_id} analytic object obligations must be sorted by id"
        )

    layers_raw = manifest.get("source_layers")
    if not isinstance(layers_raw, list) or len(layers_raw) != len(domain):
        raise ValidationError(
            f"check {check_id} analytic object source_layers must exactly cover its domain"
        )
    seen_counts: list[int] = []
    for number, layer in enumerate(layers_raw):
        if not isinstance(layer, dict):
            raise ValidationError(
                f"check {check_id} analytic object source layer {number} is malformed"
            )
        slot_count = layer.get("slot_count")
        seen_counts.append(slot_count)
        coefficient = layer.get("coefficient")
        try:
            parsed_coefficient = Fraction(coefficient)
        except (TypeError, ValueError, ZeroDivisionError) as exc:
            raise ValidationError(
                f"check {check_id} analytic object source layer {slot_count} has "
                "invalid rational coefficient"
            ) from exc
        if not isinstance(coefficient, str) or str(parsed_coefficient) != coefficient:
            raise ValidationError(
                f"check {check_id} analytic object source layer {slot_count} "
                "coefficient must be a canonical rational string"
            )
        coefficient_claim_id = layer.get("coefficient_claim_id")
        if parsed_coefficient not in {Fraction(-1), Fraction(0), Fraction(1)}:
            claim = coefficient_claims.get(coefficient_claim_id)
            if claim is None:
                raise ValidationError(
                    f"check {check_id} analytic object source layer {slot_count} has "
                    "an unbound nonunit coefficient"
                )
            if (
                claim["coefficient"] != coefficient
                or claim["relation"] != "exact"
                or claim["status"] != "proved"
            ):
                raise ValidationError(
                    f"check {check_id} analytic object source layer {slot_count} "
                    "nonunit coefficient is not bound to a proved exact claim"
                )
        elif coefficient_claim_id is not None:
            raise ValidationError(
                f"check {check_id} analytic object source layer {slot_count} binds a "
                "unit coefficient to an unnecessary coefficient claim"
            )
        disposition = layer.get("disposition")
        if disposition not in ANALYTIC_OBJECT_LAYER_DISPOSITIONS:
            raise ValidationError(
                f"check {check_id} analytic object source layer {slot_count} has "
                "invalid disposition"
            )
        layer_obligations = _analytic_sorted_unique_strings(
            layer.get("required_obligation_ids", []),
            label=(
                f"check {check_id} analytic object source layer {slot_count} "
                "required_obligation_ids"
            ),
        )
        unknown = sorted(set(layer_obligations) - set(obligations))
        if unknown:
            raise ValidationError(
                f"check {check_id} analytic object source layer {slot_count} "
                "references unknown obligations: " + ", ".join(unknown)
            )
        if parsed_coefficient != 0 and disposition == "cancelled":
            raise ValidationError(
                f"check {check_id} silently cancels nonzero source layer {slot_count}"
            )
        if disposition.endswith("-open") and not layer_obligations:
            raise ValidationError(
                f"check {check_id} open source layer {slot_count} has no named obligation"
            )
    if seen_counts != domain:
        raise ValidationError(
            f"check {check_id} analytic object source_layers must be sorted and exactly "
            "match source_slot_domain"
        )

    openings_raw = manifest.get("factor_openings", [])
    if not isinstance(openings_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object factor_openings must be an array"
        )
    opening_ids: list[str] = []
    for number, opening in enumerate(openings_raw):
        if not isinstance(opening, dict):
            raise ValidationError(
                f"check {check_id} analytic object factor opening {number} is malformed"
            )
        opening_id = opening.get("id")
        if not isinstance(opening_id, str) or not opening_id:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {number} has no id"
            )
        opening_ids.append(opening_id)
        for field in ("coordinate_id", "identity"):
            if not isinstance(opening.get(field), str) or not opening[field]:
                raise ValidationError(
                    f"check {check_id} analytic object factor opening {opening_id} "
                    f"{field} must be nonempty"
                )
        status = opening.get("status")
        if status not in ANALYTIC_OBJECT_FACTOR_OPENING_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} has "
                "invalid status"
            )
        if not isinstance(opening.get("required_for_endpoint"), bool):
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} "
                "required_for_endpoint must be boolean"
            )
        factor_ids = _analytic_sorted_unique_strings(
            opening.get("factor_ids", []),
            label=(
                f"check {check_id} analytic object factor opening {opening_id} factor_ids"
            ),
        )
        if len(factor_ids) < 2:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} must "
                "retain at least two factors"
            )
        opening_obligations = _analytic_sorted_unique_strings(
            opening.get("required_obligation_ids", []),
            label=(
                f"check {check_id} analytic object factor opening {opening_id} "
                "required_obligation_ids"
            ),
        )
        unknown = sorted(set(opening_obligations) - set(obligations))
        if unknown:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} "
                "references unknown obligations: " + ", ".join(unknown)
            )
        if opening.get("unit_only_assumption") is not False:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} must set "
                "unit_only_assumption=false"
            )
        evidence = _analytic_sorted_unique_strings(
            opening.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic object factor opening {opening_id} "
                "evidence_check_ids"
            ),
        )
        if status == "proved" and not evidence:
            raise ValidationError(
                f"check {check_id} analytic object factor opening {opening_id} is "
                "proved without evidence checks"
            )
    if opening_ids != sorted(set(opening_ids)):
        raise ValidationError(
            f"check {check_id} analytic object factor openings must be sorted by "
            "unique id"
        )

    reference_consumptions_raw = manifest.get("reference_consumptions", [])
    if not isinstance(reference_consumptions_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object reference_consumptions must be an array"
        )
    reference_consumption_ids: list[str] = []
    for number, consumption in enumerate(reference_consumptions_raw):
        if not isinstance(consumption, dict):
            raise ValidationError(
                f"check {check_id} analytic reference consumption {number} is malformed"
            )
        consumption_id = consumption.get("id")
        if not isinstance(consumption_id, str) or not consumption_id:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {number} has no id"
            )
        reference_consumption_ids.append(consumption_id)
        reference_id = consumption.get("reference_id")
        if not isinstance(reference_id, str) or not reference_id:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "has no reference_id"
            )
        signatures: dict[str, dict[str, str]] = {}
        for signature_name in ("source_signature", "target_signature"):
            signature = consumption.get(signature_name)
            if not isinstance(signature, dict):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} {signature_name} is malformed"
                )
            expected_fields = {
                "carrier",
                "normalization",
                "parameter_dependence",
                "weight_class",
            }
            if set(signature) != expected_fields or not all(
                isinstance(signature.get(field), str) and signature[field]
                for field in expected_fields
            ):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} {signature_name} must give exactly the "
                    "carrier, normalization, parameter_dependence and weight_class"
                )
            signatures[signature_name] = signature
        transport_status = consumption.get("transport_status")
        if transport_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "has invalid transport_status"
            )
        transport_definition_ids = _analytic_sorted_unique_strings(
            consumption.get("transport_definition_ids", []),
            label=(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "transport_definition_ids"
            ),
        )
        transport_evidence = _analytic_sorted_unique_strings(
            consumption.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "evidence_check_ids"
            ),
        )
        exact_transport = consumption.get("exact_transport")
        if not isinstance(exact_transport, str) or not exact_transport:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "exact_transport must be nonempty"
            )
        variable_role_mappings = consumption.get("variable_role_mappings")
        if variable_role_mappings is not None:
            if not isinstance(variable_role_mappings, list) or not variable_role_mappings:
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} variable_role_mappings must be a nonempty array"
                )
            role_mapping_ids: list[str] = []
            for mapping_number, mapping in enumerate(variable_role_mappings):
                if not isinstance(mapping, dict):
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role mapping {mapping_number} "
                        "is malformed"
                    )
                role_id = mapping.get("role_id")
                if not isinstance(role_id, str) or not role_id:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role mapping {mapping_number} "
                        "has no role_id"
                    )
                role_mapping_ids.append(role_id)
                for field in (
                    "source_symbol",
                    "source_role",
                    "target_expression",
                    "target_role",
                ):
                    if not isinstance(mapping.get(field), str) or not mapping[field].strip():
                        raise ValidationError(
                            f"check {check_id} analytic reference consumption "
                            f"{consumption_id} variable role {role_id} has no {field}"
                        )
                relation = mapping.get("relation")
                if relation not in {"exact-instance", "proved-bridge", "forbidden"}:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} has invalid relation"
                    )
                mapping_status = mapping.get("status")
                if mapping_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} has invalid status"
                    )
                if not isinstance(mapping.get("required_for_endpoint"), bool):
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} "
                        "required_for_endpoint must be boolean"
                    )
                role_definitions = _analytic_sorted_unique_strings(
                    mapping.get("transport_definition_ids", []),
                    label=(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} "
                        "transport_definition_ids"
                    ),
                )
                role_evidence = _analytic_sorted_unique_strings(
                    mapping.get("evidence_check_ids", []),
                    label=(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} evidence_check_ids"
                    ),
                )
                if relation == "exact-instance":
                    if mapping["source_role"] != mapping["target_role"]:
                        raise ValidationError(
                            f"check {check_id} analytic reference consumption "
                            f"{consumption_id} variable role {role_id} changes "
                            f"{mapping['source_role']} to {mapping['target_role']} but "
                            "claims exact-instance"
                        )
                    if role_definitions:
                        raise ValidationError(
                            f"check {check_id} analytic reference consumption "
                            f"{consumption_id} exact variable role {role_id} declares "
                            "a transport definition"
                        )
                if relation == "proved-bridge" and not role_definitions:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} bridged variable role {role_id} has no "
                        "transport definition"
                    )
                if relation == "forbidden" and mapping_status != "open":
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} forbidden variable role {role_id} cannot "
                        "be proved"
                    )
                if mapping_status == "proved" and not role_evidence:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} variable role {role_id} is proved without "
                        "evidence checks"
                    )
            if role_mapping_ids != sorted(set(role_mapping_ids)):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} variable role mappings must be sorted by "
                    "unique role_id"
                )
        source_requirement_mappings = consumption.get(
            "source_requirement_mappings"
        )
        extra_consumer_hypotheses = consumption.get(
            "extra_consumer_hypotheses"
        )
        has_hypothesis_ledger = (
            source_requirement_mappings is not None
            or extra_consumer_hypotheses is not None
            or variable_role_mappings is not None
            or consumption.get("reference_contract_sha256") is not None
        )
        if has_hypothesis_ledger:
            contract_sha256 = consumption.get("reference_contract_sha256")
            if (
                not isinstance(contract_sha256, str)
                or not re.fullmatch(r"[0-9a-f]{64}", contract_sha256)
            ):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} reference_contract_sha256 is malformed"
                )
            if not isinstance(source_requirement_mappings, list):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} source_requirement_mappings must be an array"
                )
            requirement_ids: list[str] = []
            for mapping_number, mapping in enumerate(source_requirement_mappings):
                if not isinstance(mapping, dict):
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} source requirement mapping "
                        f"{mapping_number} is malformed"
                    )
                requirement_id = mapping.get("requirement_id")
                if not isinstance(requirement_id, str) or not requirement_id:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} source requirement mapping "
                        f"{mapping_number} has no requirement_id"
                    )
                requirement_ids.append(requirement_id)
                for field in ("source_statement", "consumer_clause", "review"):
                    if not isinstance(mapping.get(field), str) or not mapping[field].strip():
                        raise ValidationError(
                            f"check {check_id} analytic reference consumption "
                            f"{consumption_id} requirement {requirement_id} has no {field}"
                        )
                relation = mapping.get("relation")
                if relation not in ANALYTIC_SOURCE_REQUIREMENT_RELATIONS:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} requirement {requirement_id} has invalid "
                        "relation"
                    )
                mapping_status = mapping.get("status")
                if mapping_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} requirement {requirement_id} has invalid status"
                    )
                mapping_definitions = _analytic_sorted_unique_strings(
                    mapping.get("transport_definition_ids", []),
                    label=(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} requirement {requirement_id} "
                        "transport_definition_ids"
                    ),
                )
                mapping_evidence = _analytic_sorted_unique_strings(
                    mapping.get("evidence_check_ids", []),
                    label=(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} requirement {requirement_id} "
                        "evidence_check_ids"
                    ),
                )
                if relation == "exact-instance" and mapping_definitions:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} exact-instance requirement {requirement_id} "
                        "declares a transport definition"
                    )
                if relation == "proved-bridge" and not mapping_definitions:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} bridged requirement {requirement_id} has no "
                        "transport definition"
                    )
                if mapping_status == "proved" and not mapping_evidence:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} requirement {requirement_id} is proved "
                        "without evidence checks"
                    )
            if requirement_ids != sorted(set(requirement_ids)):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} source requirement mappings must be sorted by "
                    "unique requirement_id"
                )
            if not isinstance(extra_consumer_hypotheses, list):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} extra_consumer_hypotheses must be an array"
                )
            extra_ids: list[str] = []
            for extra_number, extra in enumerate(extra_consumer_hypotheses):
                if not isinstance(extra, dict):
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_number} is malformed"
                    )
                extra_id = extra.get("id")
                if not isinstance(extra_id, str) or not extra_id:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_number} has no id"
                    )
                extra_ids.append(extra_id)
                for field in ("statement", "provenance"):
                    if not isinstance(extra.get(field), str) or not extra[field].strip():
                        raise ValidationError(
                            f"check {check_id} analytic reference consumption "
                            f"{consumption_id} extra hypothesis {extra_id} has no {field}"
                        )
                extra_status = extra.get("status")
                if extra_status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_id} has invalid status"
                    )
                if not isinstance(extra.get("required_for_endpoint"), bool):
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_id} "
                        "required_for_endpoint must be boolean"
                    )
                extra_evidence = _analytic_sorted_unique_strings(
                    extra.get("evidence_check_ids", []),
                    label=(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_id} "
                        "evidence_check_ids"
                    ),
                )
                if extra_status == "proved" and not extra_evidence:
                    raise ValidationError(
                        f"check {check_id} analytic reference consumption "
                        f"{consumption_id} extra hypothesis {extra_id} is proved "
                        "without evidence checks"
                    )
            if extra_ids != sorted(set(extra_ids)):
                raise ValidationError(
                    f"check {check_id} analytic reference consumption "
                    f"{consumption_id} extra hypotheses must be sorted by unique id"
                )
        signatures_differ = (
            signatures["source_signature"] != signatures["target_signature"]
        )
        if signatures_differ and not transport_definition_ids:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "changes the source-consumer signature without a transport definition"
            )
        if transport_status == "proved" and not transport_evidence:
            raise ValidationError(
                f"check {check_id} analytic reference consumption {consumption_id} "
                "claims a proved transport without evidence checks"
            )
    if reference_consumption_ids != sorted(set(reference_consumption_ids)):
        raise ValidationError(
            f"check {check_id} analytic reference consumptions must be sorted by "
            "unique id"
        )

    filtration_transports_raw = manifest.get("filtration_transports", [])
    if not isinstance(filtration_transports_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object filtration_transports must be an array"
        )
    filtration_transport_ids: list[str] = []
    for number, transport in enumerate(filtration_transports_raw):
        if not isinstance(transport, dict):
            raise ValidationError(
                f"check {check_id} analytic filtration transport {number} is malformed"
            )
        transport_id = transport.get("id")
        if not isinstance(transport_id, str) or not transport_id:
            raise ValidationError(
                f"check {check_id} analytic filtration transport {number} has no id"
            )
        filtration_transport_ids.append(transport_id)
        signatures: dict[str, dict[str, str]] = {}
        for signature_name in ("source_signature", "target_signature"):
            signature = transport.get(signature_name)
            if not isinstance(signature, dict):
                raise ValidationError(
                    f"check {check_id} analytic filtration transport {transport_id} "
                    f"{signature_name} is malformed"
                )
            expected_fields = {
                "coefficient_attachment",
                "filter_predicate",
                "filter_scope",
                "summation_indices",
            }
            if set(signature) != expected_fields or not all(
                isinstance(signature.get(field), str) and signature[field]
                for field in expected_fields
            ):
                raise ValidationError(
                    f"check {check_id} analytic filtration transport {transport_id} "
                    f"{signature_name} must give exactly coefficient_attachment, "
                    "filter_predicate, filter_scope and summation_indices"
                )
            signatures[signature_name] = signature
        status = transport.get("transport_status")
        if status not in ANALYTIC_FILTRATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic filtration transport {transport_id} "
                "has invalid transport_status"
            )
        definition_ids = _analytic_sorted_unique_strings(
            transport.get("transport_definition_ids", []),
            label=(
                f"check {check_id} analytic filtration transport {transport_id} "
                "transport_definition_ids"
            ),
        )
        evidence_ids = _analytic_sorted_unique_strings(
            transport.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic filtration transport {transport_id} "
                "evidence_check_ids"
            ),
        )
        exact_transport = transport.get("exact_transport")
        if not isinstance(exact_transport, str) or not exact_transport:
            raise ValidationError(
                f"check {check_id} analytic filtration transport {transport_id} "
                "exact_transport must be nonempty"
            )
        if signatures["source_signature"] != signatures["target_signature"]:
            if not definition_ids:
                raise ValidationError(
                    f"check {check_id} analytic filtration transport {transport_id} "
                    "moves or changes an occurrence filter without a transport definition"
                )
            if status != "proved":
                raise ValidationError(
                    f"check {check_id} analytic filtration transport {transport_id} "
                    "changes the filtered sum but its transport remains open"
                )
        if status == "proved" and not evidence_ids:
            raise ValidationError(
                f"check {check_id} analytic filtration transport {transport_id} "
                "claims a proved transport without evidence checks"
            )
    if filtration_transport_ids != sorted(set(filtration_transport_ids)):
        raise ValidationError(
            f"check {check_id} analytic filtration transports must be sorted by unique id"
        )

    joint_predicate_transports_raw = manifest.get("joint_predicate_transports", [])
    if not isinstance(joint_predicate_transports_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object joint_predicate_transports must be an array"
        )
    joint_predicate_transport_ids: list[str] = []
    for number, transport in enumerate(joint_predicate_transports_raw):
        if not isinstance(transport, dict):
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {number} is malformed"
            )
        transport_id = transport.get("id")
        if not isinstance(transport_id, str) or not transport_id:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {number} has no id"
            )
        joint_predicate_transport_ids.append(transport_id)
        coordinate_ids = _analytic_sorted_unique_strings(
            transport.get("coordinate_ids", []),
            label=(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "coordinate_ids"
            ),
        )
        if len(coordinate_ids) < 2:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "must bind at least two coordinates"
            )
        for field in (
            "source_joint_predicate",
            "target_encoding",
            "encoding_scope",
            "exact_transport",
        ):
            if not isinstance(transport.get(field), str) or not transport[field].strip():
                raise ValidationError(
                    f"check {check_id} analytic joint-predicate transport "
                    f"{transport_id} has no {field}"
                )
        encoding_mode = transport.get("encoding_mode")
        if encoding_mode not in ANALYTIC_JOINT_PREDICATE_ENCODING_MODES:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "has invalid encoding_mode"
            )
        status = transport.get("transport_status")
        if status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "has invalid transport_status"
            )
        definition_ids = _analytic_sorted_unique_strings(
            transport.get("transport_definition_ids", []),
            label=(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "transport_definition_ids"
            ),
        )
        evidence_ids = _analytic_sorted_unique_strings(
            transport.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "evidence_check_ids"
            ),
        )
        if encoding_mode == "dropped" and status == "proved":
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "drops a cross-coordinate predicate but claims it is proved"
            )
        if status == "proved" and not definition_ids:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "claims a proved encoding without a transport definition"
            )
        if status == "proved" and not evidence_ids:
            raise ValidationError(
                f"check {check_id} analytic joint-predicate transport {transport_id} "
                "claims a proved encoding without evidence checks"
            )
    if joint_predicate_transport_ids != sorted(set(joint_predicate_transport_ids)):
        raise ValidationError(
            f"check {check_id} analytic joint-predicate transports must be sorted by "
            "unique id"
        )

    estimate_domain_transports_raw = manifest.get("estimate_domain_transports", [])
    if not isinstance(estimate_domain_transports_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object estimate_domain_transports must be an array"
        )
    estimate_domain_transport_ids: list[str] = []
    for number, transport in enumerate(estimate_domain_transports_raw):
        if not isinstance(transport, dict):
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {number} is malformed"
            )
        transport_id = transport.get("id")
        if not isinstance(transport_id, str) or not transport_id:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {number} has no id"
            )
        estimate_domain_transport_ids.append(transport_id)
        for field in ("source_object", "target_object", "exact_transport"):
            if not isinstance(transport.get(field), str) or not transport[field].strip():
                raise ValidationError(
                    f"check {check_id} analytic estimate-domain transport "
                    f"{transport_id} has no {field}"
                )
        source_domain = transport.get("source_domain")
        target_domain = transport.get("target_domain")
        if source_domain not in ANALYTIC_ESTIMATE_DOMAINS:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "has invalid source_domain"
            )
        if target_domain not in ANALYTIC_ESTIMATE_DOMAINS:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "has invalid target_domain"
            )
        status = transport.get("transport_status")
        if status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "has invalid transport_status"
            )
        definition_ids = _analytic_sorted_unique_strings(
            transport.get("transport_definition_ids", []),
            label=(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "transport_definition_ids"
            ),
        )
        evidence_ids = _analytic_sorted_unique_strings(
            transport.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "evidence_check_ids"
            ),
        )
        changes_domain_or_object = (
            source_domain != target_domain
            or transport["source_object"] != transport["target_object"]
        )
        if changes_domain_or_object and status == "proved" and not definition_ids:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "changes estimate domain or object without a transport definition"
            )
        if status == "proved" and not evidence_ids:
            raise ValidationError(
                f"check {check_id} analytic estimate-domain transport {transport_id} "
                "claims a proved transport without evidence checks"
            )
    if estimate_domain_transport_ids != sorted(set(estimate_domain_transport_ids)):
        raise ValidationError(
            f"check {check_id} analytic estimate-domain transports must be sorted by "
            "unique id"
        )

    coordinate_consumptions_raw = manifest.get("coordinate_consumptions", [])
    if not isinstance(coordinate_consumptions_raw, list):
        raise ValidationError(
            f"check {check_id} analytic object coordinate_consumptions must be an array"
        )
    coordinate_consumption_ids: list[str] = []
    for number, consumption in enumerate(coordinate_consumptions_raw):
        if not isinstance(consumption, dict):
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {number} is malformed"
            )
        consumption_id = consumption.get("id")
        if not isinstance(consumption_id, str) or not consumption_id:
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {number} has no id"
            )
        coordinate_consumption_ids.append(consumption_id)
        for field in (
            "coordinate_id",
            "source_role",
            "target_role",
            "consumption_scope",
            "exact_transport",
        ):
            if not isinstance(consumption.get(field), str) or not consumption[field].strip():
                raise ValidationError(
                    f"check {check_id} analytic coordinate consumption "
                    f"{consumption_id} has no {field}"
                )
        mode = consumption.get("consumption_mode")
        if mode not in ANALYTIC_COORDINATE_CONSUMPTION_MODES:
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "has invalid consumption_mode"
            )
        status = consumption.get("consumption_status")
        if status not in ANALYTIC_OBJECT_OBLIGATION_STATUSES:
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "has invalid consumption_status"
            )
        definition_ids = _analytic_sorted_unique_strings(
            consumption.get("transport_definition_ids", []),
            label=(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "transport_definition_ids"
            ),
        )
        evidence_ids = _analytic_sorted_unique_strings(
            consumption.get("evidence_check_ids", []),
            label=(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "evidence_check_ids"
            ),
        )
        if mode == "dropped" and status == "proved":
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "drops a load-bearing coordinate but claims it is proved"
            )
        if status == "proved" and not definition_ids:
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "claims proved consumption without a transport definition"
            )
        if status == "proved" and not evidence_ids:
            raise ValidationError(
                f"check {check_id} analytic coordinate consumption {consumption_id} "
                "claims proved consumption without evidence checks"
            )
    if coordinate_consumption_ids != sorted(set(coordinate_consumption_ids)):
        raise ValidationError(
            f"check {check_id} analytic coordinate consumptions must be sorted by unique id"
        )

    open_required = sorted(
        obligation_id
        for obligation_id, obligation in obligations.items()
        if obligation["required_for_endpoint"] and obligation["status"] == "open"
    )
    if closure_claim and modulus_status != "proved":
        raise ValidationError(
            f"check {check_id} claims closure with open modulus capacity"
        )
    if closure_claim and open_required:
        raise ValidationError(
            f"check {check_id} claims closure with open endpoint obligations: "
            + ", ".join(open_required)
        )
    open_required_factor_openings = sorted(
        opening["id"]
        for opening in openings_raw
        if opening["required_for_endpoint"] and opening["status"] == "open"
    )
    if closure_claim and open_required_factor_openings:
        raise ValidationError(
            f"check {check_id} claims closure with open factor openings: "
            + ", ".join(open_required_factor_openings)
        )
    open_reference_transports = sorted(
        consumption["id"]
        for consumption in reference_consumptions_raw
        if consumption["transport_status"] == "open"
    )
    if closure_claim and open_reference_transports:
        raise ValidationError(
            f"check {check_id} claims closure with open source-consumer transports: "
            + ", ".join(open_reference_transports)
        )
    open_variable_roles = sorted(
        f"{consumption['id']}:{mapping['role_id']}"
        for consumption in reference_consumptions_raw
        for mapping in consumption.get("variable_role_mappings", [])
        if mapping["required_for_endpoint"]
        and (mapping["status"] == "open" or mapping["relation"] == "forbidden")
    )
    if closure_claim and open_variable_roles:
        raise ValidationError(
            f"check {check_id} claims closure with open or forbidden theorem-variable "
            "role mappings: " + ", ".join(open_variable_roles)
        )
    open_source_requirements = sorted(
        f"{consumption['id']}:{mapping['requirement_id']}"
        for consumption in reference_consumptions_raw
        for mapping in consumption.get("source_requirement_mappings", [])
        if mapping["status"] == "open"
    )
    if closure_claim and open_source_requirements:
        raise ValidationError(
            f"check {check_id} claims closure with open source-hypothesis mappings: "
            + ", ".join(open_source_requirements)
        )
    open_extra_hypotheses = sorted(
        f"{consumption['id']}:{extra['id']}"
        for consumption in reference_consumptions_raw
        for extra in consumption.get("extra_consumer_hypotheses", [])
        if extra["required_for_endpoint"] and extra["status"] == "open"
    )
    if closure_claim and open_extra_hypotheses:
        raise ValidationError(
            f"check {check_id} claims closure with open extra consumer hypotheses: "
            + ", ".join(open_extra_hypotheses)
        )
    open_filtration_transports = sorted(
        transport["id"]
        for transport in filtration_transports_raw
        if transport["transport_status"] == "open"
    )
    if closure_claim and open_filtration_transports:
        raise ValidationError(
            f"check {check_id} claims closure with open occurrence-filter transports: "
            + ", ".join(open_filtration_transports)
        )
    open_joint_predicate_transports = sorted(
        transport["id"]
        for transport in joint_predicate_transports_raw
        if transport["transport_status"] == "open"
        or transport["encoding_mode"] == "dropped"
    )
    if closure_claim and open_joint_predicate_transports:
        raise ValidationError(
            f"check {check_id} claims closure with open or dropped joint predicates: "
            + ", ".join(open_joint_predicate_transports)
        )
    open_estimate_domain_transports = sorted(
        transport["id"]
        for transport in estimate_domain_transports_raw
        if transport["transport_status"] == "open"
    )
    if closure_claim and open_estimate_domain_transports:
        raise ValidationError(
            f"check {check_id} claims closure with open estimate-domain transports: "
            + ", ".join(open_estimate_domain_transports)
        )
    open_coordinate_consumptions = sorted(
        consumption["id"]
        for consumption in coordinate_consumptions_raw
        if consumption["consumption_status"] == "open"
        or consumption["consumption_mode"] == "dropped"
    )
    if closure_claim and open_coordinate_consumptions:
        raise ValidationError(
            f"check {check_id} claims closure with open or dropped coordinate "
            "consumptions: " + ", ".join(open_coordinate_consumptions)
        )
    unproved_endpoint_coefficients = sorted(
        claim_id
        for claim_id, claim in coefficient_claims.items()
        if claim["required_for_endpoint"]
        and (claim["status"] != "proved" or claim["consumability"] != "producer")
    )
    if closure_claim and unproved_endpoint_coefficients:
        raise ValidationError(
            f"check {check_id} claims closure with unproved or non-producer endpoint "
            "coefficient claims: " + ", ".join(unproved_endpoint_coefficients)
        )
    return manifest


def _validate_analytic_object_contracts(
    root: Path,
    *,
    graph: dict[str, Any],
    references: dict[str, dict[str, Any]],
    reference_contracts: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> None:
    configured = _analytic_object_contract_policy(policy)
    manifests = {
        check_id: manifest
        for check_id, item in checks.items()
        if (manifest := _analytic_object_contract(root, check_id, item)) is not None
    }
    all_evidence_ids: set[str] = set()
    for manifest in manifests.values():
        all_evidence_ids.update(manifest["modulus_capacity"]["evidence_check_ids"])
        for obligation in manifest["obligations"]:
            all_evidence_ids.update(obligation["evidence_check_ids"])
        for opening in manifest.get("factor_openings", []):
            all_evidence_ids.update(opening["evidence_check_ids"])
        for claim in manifest.get("coefficient_claims", []):
            all_evidence_ids.update(claim["evidence_check_ids"])
        for consumption in manifest.get("reference_consumptions", []):
            all_evidence_ids.update(consumption["evidence_check_ids"])
            for mapping in consumption.get("variable_role_mappings", []):
                all_evidence_ids.update(mapping["evidence_check_ids"])
            for mapping in consumption.get("source_requirement_mappings", []):
                all_evidence_ids.update(mapping["evidence_check_ids"])
            for extra in consumption.get("extra_consumer_hypotheses", []):
                all_evidence_ids.update(extra["evidence_check_ids"])
        for transport in manifest.get("filtration_transports", []):
            all_evidence_ids.update(transport["evidence_check_ids"])
        for transport in manifest.get("joint_predicate_transports", []):
            all_evidence_ids.update(transport["evidence_check_ids"])
        for transport in manifest.get("estimate_domain_transports", []):
            all_evidence_ids.update(transport["evidence_check_ids"])
        for consumption in manifest.get("coordinate_consumptions", []):
            all_evidence_ids.update(consumption["evidence_check_ids"])
        budget = manifest.get("asymptotic_log_budget")
        if isinstance(budget, dict):
            base = budget.get("base_mass", {})
            if isinstance(base, dict):
                all_evidence_ids.update(base.get("evidence_check_ids", []))
            for step in budget.get("steps", []):
                if isinstance(step, dict):
                    all_evidence_ids.update(step.get("evidence_check_ids", []))
            endpoint = budget.get("endpoint", {})
            if isinstance(endpoint, dict):
                all_evidence_ids.update(endpoint.get("evidence_check_ids", []))
    unknown_evidence = sorted(all_evidence_ids - set(checks))
    issues: list[str] = []
    if unknown_evidence:
        issues.append(
            "analytic object contracts reference unknown evidence checks: "
            + ", ".join(unknown_evidence)
        )
    missing_checks = sorted(set(configured["required_check_ids"]) - set(checks))
    if missing_checks:
        issues.append(
            "analytic object contract policy references unknown checks: "
            + ", ".join(missing_checks)
        )
    missing_manifests = sorted(set(configured["required_check_ids"]) - set(manifests))
    if missing_manifests:
        issues.append(
            "required checks have no analytic object contract: "
            + ", ".join(missing_manifests)
        )
    required_reference_checks = set(
        configured["required_reference_consumption_check_ids"]
    )
    unknown_reference_checks = sorted(required_reference_checks - set(checks))
    if unknown_reference_checks:
        issues.append(
            "analytic object reference-consumption policy references unknown checks: "
            + ", ".join(unknown_reference_checks)
        )
    missing_reference_manifests = sorted(required_reference_checks - set(manifests))
    if missing_reference_manifests:
        issues.append(
            "reference-consumption checks have no analytic object contract: "
            + ", ".join(missing_reference_manifests)
        )
    missing_reference_consumptions = sorted(
        check_id
        for check_id in required_reference_checks
        if check_id in manifests
        and not manifests[check_id].get("reference_consumptions")
    )
    if missing_reference_consumptions:
        issues.append(
            "required analytic object contracts have no source-consumer signature "
            "ledger: " + ", ".join(missing_reference_consumptions)
        )
    required_hypothesis_checks = set(
        configured["required_reference_hypothesis_mapping_check_ids"]
    )
    unknown_hypothesis_checks = sorted(required_hypothesis_checks - set(checks))
    if unknown_hypothesis_checks:
        issues.append(
            "analytic source-hypothesis policy references unknown checks: "
            + ", ".join(unknown_hypothesis_checks)
        )
    missing_hypothesis_manifests = sorted(
        required_hypothesis_checks - set(manifests)
    )
    if missing_hypothesis_manifests:
        issues.append(
            "source-hypothesis checks have no analytic object contract: "
            + ", ".join(missing_hypothesis_manifests)
        )
    for check_id, manifest in manifests.items():
        enforce_hypothesis_mapping = check_id in required_hypothesis_checks
        consumptions = manifest.get("reference_consumptions", [])
        if enforce_hypothesis_mapping and not consumptions:
            issues.append(
                f"check {check_id} has no reference consumption to map source hypotheses"
            )
            continue
        for consumption in consumptions:
            has_mapping = "source_requirement_mappings" in consumption
            if enforce_hypothesis_mapping and not has_mapping:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} has "
                    "no source-hypothesis ledger"
                )
                continue
            if not has_mapping:
                continue
            reference_id = consumption["reference_id"]
            reference = references.get(reference_id)
            contract = reference_contracts.get(reference_id)
            if reference is None:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses unknown reference {reference_id}"
                )
                continue
            if contract is None:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses reference {reference_id} without a source contract"
                )
                continue
            contract_pin = reference.get("contract")
            if not isinstance(contract_pin, dict):
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses reference {reference_id} without a pinned source contract"
                )
                continue
            expected_sha = normalize_hash(str(contract_pin.get("sha256", "")))
            actual_sha = normalize_hash(consumption["reference_contract_sha256"])
            if actual_sha != expected_sha:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"source contract hash drifted for {reference_id}"
                )
            mappings = {
                mapping["requirement_id"]: mapping
                for mapping in consumption["source_requirement_mappings"]
            }
            source_requirements = {
                requirement["id"]: requirement["statement"]
                for requirement in contract["requirements"]
            }
            if set(mappings) != set(source_requirements):
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"does not exactly cover source requirements for {reference_id}"
                )
                continue
            for requirement_id, source_statement in source_requirements.items():
                if mappings[requirement_id]["source_statement"] != source_statement:
                    issues.append(
                        f"check {check_id} reference consumption {consumption['id']} "
                        f"source statement drifted for requirement {requirement_id}"
                    )
    required_variable_role_checks = set(
        configured["required_reference_variable_role_mapping_check_ids"]
    )
    unknown_variable_role_checks = sorted(required_variable_role_checks - set(checks))
    if unknown_variable_role_checks:
        issues.append(
            "analytic theorem-variable-role policy references unknown checks: "
            + ", ".join(unknown_variable_role_checks)
        )
    missing_variable_role_manifests = sorted(
        required_variable_role_checks - set(manifests)
    )
    if missing_variable_role_manifests:
        issues.append(
            "theorem-variable-role checks have no analytic object contract: "
            + ", ".join(missing_variable_role_manifests)
        )
    for check_id in sorted(required_variable_role_checks & set(manifests)):
        consumptions = manifests[check_id].get("reference_consumptions", [])
        if not consumptions:
            issues.append(
                f"check {check_id} has no reference consumption to map theorem "
                "variable roles"
            )
            continue
        for consumption in consumptions:
            role_mappings = consumption.get("variable_role_mappings")
            if not role_mappings:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    "has no theorem-variable role ledger"
                )
                continue
            reference_id = consumption["reference_id"]
            reference = references.get(reference_id)
            contract = reference_contracts.get(reference_id)
            if reference is None:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses unknown reference {reference_id}"
                )
                continue
            if contract is None:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses reference {reference_id} without a source contract"
                )
                continue
            contract_roles = contract.get("variable_roles")
            if not contract_roles:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"uses source contract {reference_id} without variable_roles"
                )
                continue
            contract_pin = reference.get("contract")
            expected_sha = normalize_hash(
                str(contract_pin.get("sha256", ""))
                if isinstance(contract_pin, dict)
                else ""
            )
            actual_sha = normalize_hash(
                str(consumption.get("reference_contract_sha256", ""))
            )
            if actual_sha != expected_sha:
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"source contract hash drifted for {reference_id}"
                )
            expected_roles = {role["id"]: role for role in contract_roles}
            mapped_roles = {mapping["role_id"]: mapping for mapping in role_mappings}
            if set(expected_roles) != set(mapped_roles):
                issues.append(
                    f"check {check_id} reference consumption {consumption['id']} "
                    f"does not exactly cover theorem variable roles for {reference_id}"
                )
                continue
            for role_id, source_role in expected_roles.items():
                mapping = mapped_roles[role_id]
                if mapping["source_symbol"] != source_role["symbol"]:
                    issues.append(
                        f"check {check_id} reference consumption {consumption['id']} "
                        f"source symbol drifted for theorem variable role {role_id}"
                    )
                if mapping["source_role"] != source_role["role"]:
                    issues.append(
                        f"check {check_id} reference consumption {consumption['id']} "
                        f"source semantic role drifted for theorem variable role {role_id}"
                    )
    required_log_budget_checks = set(configured["required_log_budget_check_ids"])
    unknown_log_budget_checks = sorted(required_log_budget_checks - set(checks))
    if unknown_log_budget_checks:
        issues.append(
            "analytic log-budget policy references unknown checks: "
            + ", ".join(unknown_log_budget_checks)
        )
    missing_log_budget_manifests = sorted(required_log_budget_checks - set(manifests))
    if missing_log_budget_manifests:
        issues.append(
            "log-budget checks have no analytic object contract: "
            + ", ".join(missing_log_budget_manifests)
        )
    missing_log_budgets = sorted(
        check_id
        for check_id in required_log_budget_checks
        if check_id in manifests
        and manifests[check_id].get("asymptotic_log_budget") is None
    )
    if missing_log_budgets:
        issues.append(
            "required analytic object contracts have no asymptotic log budget: "
            + ", ".join(missing_log_budgets)
        )
    required_filtration_checks = set(configured["required_filtration_check_ids"])
    unknown_filtration_checks = sorted(required_filtration_checks - set(checks))
    if unknown_filtration_checks:
        issues.append(
            "analytic filtration policy references unknown checks: "
            + ", ".join(unknown_filtration_checks)
        )
    missing_filtration_manifests = sorted(required_filtration_checks - set(manifests))
    if missing_filtration_manifests:
        issues.append(
            "filtration checks have no analytic object contract: "
            + ", ".join(missing_filtration_manifests)
        )
    missing_filtration_ledgers = sorted(
        check_id
        for check_id in required_filtration_checks
        if check_id in manifests
        and not manifests[check_id].get("filtration_transports")
    )
    if missing_filtration_ledgers:
        issues.append(
            "required analytic object contracts have no occurrence-filter ledger: "
            + ", ".join(missing_filtration_ledgers)
        )
    required_joint_predicate_checks = set(
        configured["required_joint_predicate_check_ids"]
    )
    unknown_joint_predicate_checks = sorted(
        required_joint_predicate_checks - set(checks)
    )
    if unknown_joint_predicate_checks:
        issues.append(
            "analytic joint-predicate policy references unknown checks: "
            + ", ".join(unknown_joint_predicate_checks)
        )
    missing_joint_predicate_manifests = sorted(
        required_joint_predicate_checks - set(manifests)
    )
    if missing_joint_predicate_manifests:
        issues.append(
            "joint-predicate checks have no analytic object contract: "
            + ", ".join(missing_joint_predicate_manifests)
        )
    missing_joint_predicate_ledgers = sorted(
        check_id
        for check_id in required_joint_predicate_checks
        if check_id in manifests
        and not manifests[check_id].get("joint_predicate_transports")
    )
    if missing_joint_predicate_ledgers:
        issues.append(
            "required analytic object contracts have no cross-coordinate "
            "joint-predicate ledger: "
            + ", ".join(missing_joint_predicate_ledgers)
        )
    required_estimate_domain_checks = set(
        configured["required_estimate_domain_check_ids"]
    )
    unknown_estimate_domain_checks = sorted(
        required_estimate_domain_checks - set(checks)
    )
    if unknown_estimate_domain_checks:
        issues.append(
            "analytic estimate-domain policy references unknown checks: "
            + ", ".join(unknown_estimate_domain_checks)
        )
    missing_estimate_domain_manifests = sorted(
        required_estimate_domain_checks - set(manifests)
    )
    if missing_estimate_domain_manifests:
        issues.append(
            "estimate-domain checks have no analytic object contract: "
            + ", ".join(missing_estimate_domain_manifests)
        )
    missing_estimate_domain_ledgers = sorted(
        check_id
        for check_id in required_estimate_domain_checks
        if check_id in manifests
        and not manifests[check_id].get("estimate_domain_transports")
    )
    if missing_estimate_domain_ledgers:
        issues.append(
            "required analytic object contracts have no estimate-domain ledger: "
            + ", ".join(missing_estimate_domain_ledgers)
        )
    required_coordinate_consumption_checks = set(
        configured["required_coordinate_consumption_check_ids"]
    )
    unknown_coordinate_consumption_checks = sorted(
        required_coordinate_consumption_checks - set(checks)
    )
    if unknown_coordinate_consumption_checks:
        issues.append(
            "analytic coordinate-consumption policy references unknown checks: "
            + ", ".join(unknown_coordinate_consumption_checks)
        )
    missing_coordinate_consumption_manifests = sorted(
        required_coordinate_consumption_checks - set(manifests)
    )
    if missing_coordinate_consumption_manifests:
        issues.append(
            "coordinate-consumption checks have no analytic object contract: "
            + ", ".join(missing_coordinate_consumption_manifests)
        )
    missing_coordinate_consumption_ledgers = sorted(
        check_id
        for check_id in required_coordinate_consumption_checks
        if check_id in manifests
        and not manifests[check_id].get("coordinate_consumptions")
    )
    if missing_coordinate_consumption_ledgers:
        issues.append(
            "required analytic object contracts have no coordinate-consumption ledger: "
            + ", ".join(missing_coordinate_consumption_ledgers)
        )
    if configured["require_coefficient_claims"]:
        missing_coefficient_claims = sorted(
            check_id
            for check_id, manifest in manifests.items()
            if not manifest.get("coefficient_claims")
        )
        if missing_coefficient_claims:
            issues.append(
                "analytic object contracts have no coefficient provenance claims: "
                + ", ".join(missing_coefficient_claims)
            )
    edges = edge_index(graph)
    missing_edges = sorted(set(configured["required_edge_ids"]) - set(edges))
    if missing_edges:
        issues.append(
            "analytic object contract policy references unknown edges: "
            + ", ".join(missing_edges)
        )
    required_principal_count = configured["required_principal_count"]
    if required_principal_count is not None:
        wrong_principal = sorted(
            check_id
            for check_id in configured["required_check_ids"]
            if check_id in manifests
            and manifests[check_id]["principal_count"] != required_principal_count
        )
        if wrong_principal:
            issues.append(
                f"analytic object contracts do not use required principal count "
                f"{required_principal_count}: " + ", ".join(wrong_principal)
            )
    for edge_id in configured["required_edge_ids"]:
        edge = edges.get(edge_id)
        if edge is None:
            continue
        edge_check_ids = set(edge.get("evidence", {}).get("checks", []))
        missing_edge_checks = sorted(
            set(configured["required_check_ids"]) - edge_check_ids
        )
        if missing_edge_checks:
            issues.append(
                f"edge {edge_id} does not consume required analytic object checks: "
                + ", ".join(missing_edge_checks)
            )
        if edge.get("status") not in configured["promoted_edge_statuses"]:
            continue
        not_ready: list[str] = []
        for check_id in configured["required_check_ids"]:
            manifest = manifests.get(check_id)
            if manifest is None:
                continue
            open_required = [
                obligation["id"]
                for obligation in manifest["obligations"]
                if obligation["required_for_endpoint"]
                and obligation["status"] == "open"
            ]
            open_factor_openings = [
                opening["id"]
                for opening in manifest.get("factor_openings", [])
                if opening["required_for_endpoint"] and opening["status"] == "open"
            ]
            if (
                not manifest["closure_claim"]
                or manifest["modulus_capacity"]["status"] != "proved"
                or open_required
                or open_factor_openings
            ):
                not_ready.append(check_id)
        if not_ready:
            issues.append(
                f"edge {edge_id} cannot be promoted while analytic object contracts "
                "remain open: " + ", ".join(sorted(not_ready))
            )
    if issues and configured["mode"] == "enforce":
        raise ValidationError("; ".join(issues))


def _pin_identity(value: dict[str, Any]) -> tuple[str, str]:
    return (
        str(value.get("path", "")),
        normalize_hash(str(value.get("sha256", ""))),
    )


def _semantic_interface_policy(policy: dict[str, Any]) -> dict[str, Any]:
    """Return the validated semantic-interface policy.

    Absence selects the safety default.  A project that deliberately retains
    audit/off behavior must record that weaker policy explicitly, and the
    resulting status is reported with reduced assurance.
    """

    raw = policy.get("semantic_interface_policy")
    if raw is None:
        raw = {"mode": "enforce"}
    if not isinstance(raw, dict):
        raise ValidationError("policy.semantic_interface_policy must be an object")
    mode = raw.get("mode", "enforce")
    if mode not in {"off", "audit", "enforce"}:
        raise ValidationError(
            "policy.semantic_interface_policy.mode must be off, audit, or enforce"
        )
    required = raw.get("required_check_kinds", ["formalization", "sat"])
    if (
        not isinstance(required, list)
        or not all(isinstance(value, str) for value in required)
        or required != sorted(set(required))
        or not all(value in SEMANTIC_INTERFACE_KIND_BY_CHECK for value in required)
    ):
        raise ValidationError(
            "policy.semantic_interface_policy.required_check_kinds must be a "
            "sorted unique subset of formalization, sat"
        )
    allowed_reference_kinds = raw.get(
        "allowed_positive_reference_kinds",
        list(DEFAULT_SEMANTIC_REFERENCE_KINDS),
    )
    if (
        not isinstance(allowed_reference_kinds, list)
        or not all(isinstance(value, str) and value for value in allowed_reference_kinds)
        or allowed_reference_kinds != sorted(set(allowed_reference_kinds))
    ):
        raise ValidationError(
            "policy.semantic_interface_policy.allowed_positive_reference_kinds "
            "must be a sorted unique string array"
        )
    forbidden_suffixes = raw.get(
        "forbidden_reference_source_suffixes",
        list(DEFAULT_FORBIDDEN_REFERENCE_SUFFIXES),
    )
    if (
        not isinstance(forbidden_suffixes, list)
        or not all(isinstance(value, str) and value for value in forbidden_suffixes)
        or forbidden_suffixes != sorted(set(forbidden_suffixes))
    ):
        raise ValidationError(
            "policy.semantic_interface_policy.forbidden_reference_source_suffixes "
            "must be a sorted unique string array"
        )
    for field in ("require_reference_source_extract", "require_reference_review"):
        value = raw.get(field, True)
        if not isinstance(value, bool):
            raise ValidationError(
                f"policy.semantic_interface_policy.{field} must be boolean"
            )
    return {
        "mode": mode,
        "required_check_kinds": required,
        "allowed_positive_reference_kinds": allowed_reference_kinds,
        "forbidden_reference_source_suffixes": forbidden_suffixes,
        "require_reference_source_extract": raw.get(
            "require_reference_source_extract", True
        ),
        "require_reference_review": raw.get("require_reference_review", True),
    }


def _kernel_composition_policy(policy: dict[str, Any]) -> dict[str, Any]:
    """Normalize the graph-to-kernel composition policy.

    The safety default is enforce.  Existing projects that deliberately retain
    a weaker bridge must say so explicitly and record why; they are then
    reported with reduced assurance rather than silently inheriting a weak
    legacy default.
    """

    raw = policy.get("kernel_composition_policy")
    if raw is None:
        return {"mode": "enforce", "reason": None, "explicit": False}
    if not isinstance(raw, dict):
        raise ValidationError(
            "policy.kernel_composition_policy must be an object"
        )
    unknown = sorted(set(raw) - {"mode", "reason"})
    if unknown:
        raise ValidationError(
            "policy.kernel_composition_policy has unknown fields: "
            + ", ".join(unknown)
        )
    mode = raw.get("mode", "enforce")
    if mode not in {"audit", "enforce", "off"}:
        raise ValidationError(
            "policy.kernel_composition_policy.mode must be off, audit, or enforce"
        )
    reason = raw.get("reason")
    if mode != "enforce":
        if not isinstance(reason, str) or not reason.strip():
            raise ValidationError(
                "reducing kernel composition requires "
                "policy.kernel_composition_policy.reason"
            )
        reason = reason.strip()
    elif reason is not None and (
        not isinstance(reason, str) or not reason.strip()
    ):
        raise ValidationError(
            "policy.kernel_composition_policy.reason must be nonblank when present"
        )
    return {
        "mode": mode,
        "reason": reason.strip() if isinstance(reason, str) else None,
        "explicit": True,
    }


def _validate_kernel_composition_trust_boundary(
    policy: dict[str, Any],
    *,
    edge_id: object,
    contract: object,
) -> None:
    """Keep opaque graph premises out of strict kernel-composition evidence."""

    if _kernel_composition_policy(policy)["mode"] != "enforce":
        return
    if not isinstance(contract, dict):
        return
    inputs = contract.get("input_claims")
    if not isinstance(inputs, list):
        return
    opaque_roots = sorted(
        {
            str(row.get("claim_id"))
            for row in inputs
            if isinstance(row, dict)
            and row.get("mode") == "root-hypothesis"
            and isinstance(row.get("claim_id"), str)
            and row.get("claim_id")
        }
    )
    if opaque_roots:
        raise ValidationError(
            f"edge {edge_id} strict kernel composition cannot consume opaque "
            "root-hypothesis inputs; replace them with kernel-backed "
            "proved-import/proved-producer evidence: "
            + ", ".join(opaque_roots)
        )


def _semantic_manifest(
    root: Path,
    check_id: str,
    item: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]] | None:
    pin = item.get("semantic_interface_manifest")
    if pin is None:
        return None
    if not isinstance(pin, dict):
        raise ValidationError(
            f"check {check_id}.semantic_interface_manifest is malformed"
        )
    path = _verify_file(root, pin, label=f"check {check_id} semantic interface")
    manifest = load_json(path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValidationError(
            f"check {check_id} semantic interface schema_version must be 1"
        )
    return pin, manifest


def _require_fqn(value: Any, *, label: str) -> str:
    if not isinstance(value, str) or LEAN_FQN_RE.fullmatch(value) is None:
        raise ValidationError(f"{label} must be a fully-qualified Lean name")
    return value


def _validate_semantic_interface(
    root: Path,
    check_id: str,
    item: dict[str, Any],
    policy: dict[str, Any],
) -> None:
    _semantic_interface_policy(policy)
    check_kind = item.get("kind")
    loaded = _semantic_manifest(root, check_id, item)
    if loaded is None:
        return
    pin, manifest = loaded
    if check_kind not in SEMANTIC_INTERFACE_KIND_BY_CHECK:
        raise ValidationError(
            f"check {check_id} may not declare a semantic interface for kind {check_kind}"
        )
    check_ids = manifest.get("check_ids")
    if (
        not isinstance(check_ids, list)
        or not all(isinstance(value, str) and value for value in check_ids)
        or check_ids != sorted(set(check_ids))
    ):
        raise ValidationError(
            f"check {check_id} semantic interface check_ids must be sorted and unique"
        )
    if check_id not in check_ids:
        raise ValidationError(
            f"check {check_id} semantic interface does not include its own check id"
        )
    reference_ids = manifest.get("reference_ids", [])
    if (
        not isinstance(reference_ids, list)
        or not all(isinstance(value, str) and value for value in reference_ids)
        or reference_ids != sorted(set(reference_ids))
    ):
        raise ValidationError(
            f"check {check_id} semantic interface reference_ids must be sorted and unique"
        )
    normalize_hash(str(manifest.get("subject_sha256", "")))
    statement = manifest.get("statement")
    if not isinstance(statement, dict):
        raise ValidationError(f"check {check_id} semantic interface has no statement")
    _verify_file(root, statement, label=f"check {check_id} semantic statement")
    interface = manifest.get("semantic_interface")
    if not isinstance(interface, dict):
        raise ValidationError(f"check {check_id} has no semantic_interface object")
    if interface.get("kind") != SEMANTIC_INTERFACE_KIND_BY_CHECK[check_kind]:
        raise ValidationError(f"check {check_id} semantic interface kind is incorrect")
    for field in ("interface_owner", "sealed_at"):
        if not isinstance(interface.get(field), str) or not interface[field].strip():
            raise ValidationError(
                f"check {check_id} semantic_interface.{field} must be nonempty"
            )
    if not isinstance(interface.get("output_claim_id"), str) or not interface[
        "output_claim_id"
    ]:
        raise ValidationError(
            f"check {check_id} semantic_interface.output_claim_id must be nonempty"
        )
    interface_pin = interface.get("interface")
    if not isinstance(interface_pin, dict):
        raise ValidationError(f"check {check_id} has no pinned semantic interface file")
    _verify_file(root, interface_pin, label=f"check {check_id} semantic interface file")
    registered_inputs = {
        _pin_identity(value)
        for value in item.get("inputs", [])
        if isinstance(value, dict)
    }
    required_pins: dict[str, dict[str, Any]] = {
        "semantic manifest": pin,
        "statement": statement,
        "interface": interface_pin,
    }
    if check_kind == "formalization":
        for field in ("endpoint_fqn", "expected_type_fqn"):
            _require_fqn(
                interface.get(field),
                label=f"check {check_id} semantic_interface.{field}",
            )
        for field in ("proof_module", "interface_module"):
            _require_fqn(
                interface.get(field),
                label=f"check {check_id} semantic_interface.{field}",
            )
        for field in ("lean_root",):
            if not isinstance(interface.get(field), str) or not interface[field]:
                raise ValidationError(
                    f"check {check_id} semantic_interface.{field} must be nonempty"
                )
        lean_root = resolve_inside(root, interface["lean_root"], must_exist=True)
        if not lean_root.is_dir():
            raise ValidationError(f"check {check_id} semantic lean_root is not a directory")
        implementation = interface.get("implementation")
        if not isinstance(implementation, dict):
            raise ValidationError(f"check {check_id} has no pinned implementation")
        _verify_file(root, implementation, label=f"check {check_id} implementation")
        required_pins["implementation"] = implementation
        lakefile = interface.get("lakefile")
        if lakefile is not None:
            if not isinstance(lakefile, dict):
                raise ValidationError(f"check {check_id} semantic lakefile is malformed")
            _verify_file(root, lakefile, label=f"check {check_id} lakefile")
            required_pins["lakefile"] = lakefile
        input_claims = interface.get("input_claims", [])
        reference_axioms = interface.get("reference_axioms", [])
        if not isinstance(input_claims, list) or not isinstance(reference_axioms, list):
            raise ValidationError(
                f"check {check_id} input_claims/reference_axioms must be arrays"
            )
        input_ids: list[str] = []
        for number, claim in enumerate(input_claims):
            if not isinstance(claim, dict):
                raise ValidationError(
                    f"check {check_id} input claim {number} is malformed"
                )
            claim_id = claim.get("claim_id")
            if not isinstance(claim_id, str) or not claim_id:
                raise ValidationError(f"check {check_id} input claim {number} has no id")
            input_ids.append(claim_id)
            mode = claim.get("mode", "legacy-axiom")
            if mode not in {
                "legacy-axiom",
                "proved-producer",
                "root-hypothesis",
            }:
                raise ValidationError(
                    f"check {check_id} input claim {claim_id} has invalid mode"
                )
            if mode in {"legacy-axiom", "root-hypothesis"}:
                _require_fqn(
                    claim.get("axiom_fqn"),
                    label=f"check {check_id} input claim {claim_id} axiom_fqn",
                )
            else:
                for field in (
                    "declaration_fqn",
                    "producer_entity_id",
                ):
                    value = claim.get(field)
                    if not isinstance(value, str) or not value.strip():
                        raise ValidationError(
                            f"check {check_id} input claim {claim_id} "
                            f"{field} must be nonempty"
                        )
                _require_fqn(
                    claim.get("declaration_fqn"),
                    label=(
                        f"check {check_id} input claim {claim_id} "
                        "declaration_fqn"
                    ),
                )
                producer_edge_id = claim.get("producer_edge_id")
                if producer_edge_id is not None and (
                    not isinstance(producer_edge_id, str)
                    or not producer_edge_id.strip()
                ):
                    raise ValidationError(
                        f"check {check_id} input claim {claim_id} "
                        "producer_edge_id must be nonempty when present"
                    )
            _require_fqn(
                claim.get("expected_type_fqn"),
                label=f"check {check_id} input claim {claim_id} expected_type_fqn",
            )
        if input_ids != sorted(set(input_ids)):
            raise ValidationError(
                f"check {check_id} semantic input claims must be sorted and unique"
            )
        axiom_reference_ids: list[str] = []
        for number, reference in enumerate(reference_axioms):
            if not isinstance(reference, dict):
                raise ValidationError(
                    f"check {check_id} reference axiom {number} is malformed"
                )
            reference_id = reference.get("reference_id")
            if not isinstance(reference_id, str) or not reference_id:
                raise ValidationError(
                    f"check {check_id} reference axiom {number} has no id"
                )
            axiom_reference_ids.append(reference_id)
            _require_fqn(
                reference.get("axiom_fqn"),
                label=f"check {check_id} reference {reference_id} axiom_fqn",
            )
            _require_fqn(
                reference.get("expected_type_fqn"),
                label=f"check {check_id} reference {reference_id} expected_type_fqn",
            )
        if axiom_reference_ids != sorted(set(axiom_reference_ids)):
            raise ValidationError(
                f"check {check_id} semantic reference axioms must be sorted and unique"
            )
        if axiom_reference_ids != reference_ids:
            raise ValidationError(
                f"check {check_id} semantic reference axioms do not exactly cover reference_ids"
            )
        timeout = interface.get("timeout_seconds", 60)
        if not isinstance(timeout, int) or isinstance(timeout, bool) or not 1 <= timeout <= 180:
            raise ValidationError(
                f"check {check_id} semantic timeout_seconds must be in [1, 180]"
            )
    else:
        if item.get("sat_manifest") != pin:
            raise ValidationError(
                f"SAT check {check_id} must use one exact SAT/semantic manifest"
            )
        contract = manifest.get("sat_contract")
        if not isinstance(contract, dict):
            raise ValidationError(f"SAT check {check_id} semantic manifest has no sat_contract")
        canonical_problem = interface.get("canonical_problem")
        if canonical_problem != contract.get("problem_input"):
            raise ValidationError(
                f"SAT check {check_id} canonical_problem must equal sat_contract.problem_input"
            )
        if isinstance(canonical_problem, dict):
            required_pins["canonical problem"] = canonical_problem
        input_claim_ids = interface.get("input_claim_ids", [])
        if (
            not isinstance(input_claim_ids, list)
            or input_claim_ids != sorted(set(input_claim_ids))
            or not all(isinstance(value, str) and value for value in input_claim_ids)
        ):
            raise ValidationError(
                f"SAT check {check_id} input_claim_ids must be sorted and unique"
            )
    missing = sorted(
        label
        for label, required_pin in required_pins.items()
        if _pin_identity(required_pin) not in registered_inputs
    )
    if missing:
        raise ValidationError(
            f"check {check_id} does not register all semantic inputs: " + ", ".join(missing)
        )


def _machine_assertion_check_ids(value: Any) -> set[str]:
    result: set[str] = set()
    if isinstance(value, dict):
        evidence = value.get("assertion_evidence")
        if isinstance(evidence, dict) and evidence.get("mode") == "machine":
            check_ids = evidence.get("check_ids", [])
            if isinstance(check_ids, list):
                result.update(
                    check_id
                    for check_id in check_ids
                    if isinstance(check_id, str) and check_id
                )
        for nested in value.values():
            result.update(_machine_assertion_check_ids(nested))
    elif isinstance(value, list):
        for nested in value:
            result.update(_machine_assertion_check_ids(nested))
    return result


def _required_semantic_check_ids(
    graph: dict[str, Any],
    checks: dict[str, dict[str, Any]],
    semantic_policy: dict[str, Any],
    *,
    prospective_edge: str | None,
) -> set[str]:
    consumed = _machine_assertion_check_ids(graph)
    for edge in graph["edges"]:
        if edge["status"] in {"candidate", "earned"} or edge["id"] == prospective_edge:
            consumed.update(_edge_evidence(edge, "checks"))
    return {
        check_id
        for check_id in consumed
        if check_id in checks
        and checks[check_id].get("kind") in semantic_policy["required_check_kinds"]
    }


def _parse_lean_axioms(output: str, *, endpoint_fqn: str) -> set[str]:
    no_axioms = re.search(
        rf"'{re.escape(endpoint_fqn)}' does not depend on any axioms",
        output,
    )
    if no_axioms is not None:
        return set()
    match = re.search(
        rf"'{re.escape(endpoint_fqn)}' depends on axioms:\s*\[(.*?)\]",
        output,
        re.DOTALL,
    )
    if match is None:
        raise ValidationError(
            f"semantic Lean probe did not report axioms for {endpoint_fqn}"
        )
    values = [value.strip() for value in match.group(1).split(",") if value.strip()]
    if not all(LEAN_NAME_RE.fullmatch(value) for value in values):
        raise ValidationError(
            f"semantic Lean probe returned malformed axioms for {endpoint_fqn}"
        )
    return set(values)


def _run_semantic_interface_probe(
    root: Path,
    check_id: str,
    item: dict[str, Any],
) -> bytes:
    loaded = _semantic_manifest(root, check_id, item)
    if loaded is None or item.get("kind") != "formalization":
        return b""
    _, manifest = loaded
    interface = manifest["semantic_interface"]
    endpoint_fqn = interface["endpoint_fqn"]
    expected_type_fqn = interface["expected_type_fqn"]
    statements = [
        f"import {interface['interface_module']}",
        f"import {interface['proof_module']}",
    ]
    expected_axioms = set(item.get("assumptions", []))
    for claim in interface.get("input_claims", []):
        if claim.get("mode", "legacy-axiom") == "proved-producer":
            statements.append(
                f"#check ({claim['declaration_fqn']} : {claim['expected_type_fqn']})"
            )
        else:
            statements.append(
                f"#check ({claim['axiom_fqn']} : {claim['expected_type_fqn']})"
            )
            expected_axioms.add(claim["axiom_fqn"])
    for reference in interface.get("reference_axioms", []):
        statements.append(
            f"#check ({reference['axiom_fqn']} : {reference['expected_type_fqn']})"
        )
        expected_axioms.add(reference["axiom_fqn"])
    statements.extend(
        [
            f"#check ({endpoint_fqn} : {expected_type_fqn})",
            f"#print axioms {endpoint_fqn}",
            "",
        ]
    )
    source_bytes = "\n".join(statements).encode("utf-8")
    with tempfile.TemporaryDirectory(prefix="proof-engine-foundation-probe-") as raw:
        source_path = Path(raw) / "SemanticInterface.lean"
        source_path.write_bytes(source_bytes)
        lakefile_pin = interface.get("lakefile")
        lakefile = (
            _verify_file(root, lakefile_pin, label=f"check {check_id} lakefile")
            if isinstance(lakefile_pin, dict)
            else None
        )
        completed = run_managed_lean_foundation_probe(
            project_root=root,
            lean_root=resolve_inside(root, interface["lean_root"], must_exist=True),
            source_path=source_path,
            source_sha256=sha256_bytes(source_bytes),
            timeout_seconds=interface.get("timeout_seconds", 60),
            lakefile=lakefile,
        )
    output = completed.stdout
    if completed.returncode != 0:
        raise ValidationError(
            f"check {check_id} semantic Lean interface probe failed; "
            + bounded_output_tails(output, "")
        )
    actual_axioms = _parse_lean_axioms(output, endpoint_fqn=endpoint_fqn)
    if actual_axioms != expected_axioms:
        missing = sorted(expected_axioms - actual_axioms)
        unexpected = sorted(actual_axioms - expected_axioms)
        details: list[str] = []
        if missing:
            details.append("unconsumed=" + ",".join(missing))
        if unexpected:
            details.append("undeclared=" + ",".join(unexpected))
        raise ValidationError(
            f"check {check_id} endpoint axiom surface is not exact: " + "; ".join(details)
        )
    return output.encode("utf-8")


def _positive_reference_semantic_issues(
    root: Path,
    reference_ids: list[str],
    references: dict[str, dict[str, Any]],
    contracts: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> list[str]:
    semantic_policy = _semantic_interface_policy(policy)
    if semantic_policy["mode"] == "off":
        return []
    issues: list[str] = []
    for reference_id in sorted(set(reference_ids)):
        reference = references[reference_id]
        prefix = f"reference {reference_id}"
        source_path = str(reference.get("path", "")).replace("\\", "/")
        if any(
            source_path.lower().endswith(suffix.lower())
            for suffix in semantic_policy["forbidden_reference_source_suffixes"]
        ):
            issues.append(f"{prefix} cites mutable project prose: {source_path}")
        if reference.get("kind") not in set(
            semantic_policy["allowed_positive_reference_kinds"]
        ):
            issues.append(
                f"{prefix} kind {reference.get('kind')!r} is not an exact semantic source"
            )
        contract = contracts.get(reference_id)
        if contract is None:
            issues.append(f"{prefix} has no source-signature contract")
            continue
        if semantic_policy["require_reference_source_extract"]:
            extract_pin = contract.get("source_extract")
            if not isinstance(extract_pin, dict):
                issues.append(f"{prefix} contract has no pinned source_extract")
            else:
                try:
                    extract_path = _verify_file(
                        root,
                        extract_pin,
                        label=f"{prefix} source extract",
                    )
                    extract_text = extract_path.read_text(
                        encoding=contract.get("source_extract_encoding", "utf-8")
                    )
                    source_statement = contract.get("source_statement")
                    if source_statement != contract.get("conclusion"):
                        issues.append(
                            f"{prefix} source_statement is not conclusion-exact"
                        )
                    elif extract_text.count(source_statement) != 1:
                        issues.append(
                            f"{prefix} exact source_statement does not occur once in source_extract"
                        )
                    for requirement in contract.get("requirements", []):
                        if requirement["statement"] not in extract_text:
                            issues.append(
                                f"{prefix} requirement {requirement['id']} is absent from source_extract"
                            )
                except (OSError, UnicodeError, ValidationError) as exc:
                    issues.append(f"{prefix} source_extract is invalid: {exc}")
        lean_axiom = contract.get("lean_axiom")
        if not isinstance(lean_axiom, dict):
            issues.append(f"{prefix} contract has no typed lean_axiom")
        else:
            try:
                _require_fqn(
                    lean_axiom.get("fqn"),
                    label=f"{prefix} lean_axiom.fqn",
                )
                _require_fqn(
                    lean_axiom.get("expected_type_fqn"),
                    label=f"{prefix} lean_axiom.expected_type_fqn",
                )
                _require_fqn(
                    lean_axiom.get("interface_module"),
                    label=f"{prefix} lean_axiom.interface_module",
                )
                interface_pin = lean_axiom.get("interface")
                if not isinstance(interface_pin, dict):
                    raise ValidationError(f"{prefix} lean_axiom has no interface pin")
                _verify_file(root, interface_pin, label=f"{prefix} axiom interface")
            except ValidationError as exc:
                issues.append(str(exc))
        if semantic_policy["require_reference_review"]:
            review = contract.get("review")
            if not isinstance(review, dict):
                issues.append(f"{prefix} contract has no independent source review")
            else:
                for field in ("reviewer", "reviewed_at"):
                    if not isinstance(review.get(field), str) or not review[field].strip():
                        issues.append(f"{prefix} review.{field} is empty")
                artifact = review.get("artifact")
                if not isinstance(artifact, dict):
                    issues.append(f"{prefix} review has no pinned artifact")
                else:
                    try:
                        _verify_file(root, artifact, label=f"{prefix} review artifact")
                    except ValidationError as exc:
                        issues.append(str(exc))
    if issues and semantic_policy["mode"] == "enforce":
        raise ValidationError("semantic Reference Gate failed:\n- " + "\n- ".join(issues))
    return issues


def _validate_sat_check(root: Path, check_id: str, item: dict[str, Any]) -> None:
    manifest_pin = item.get("sat_manifest")
    if not isinstance(manifest_pin, dict):
        raise ValidationError(f"SAT check {check_id} has no sat_manifest")
    manifest_path = _verify_file(
        root,
        manifest_pin,
        label=f"SAT check {check_id} manifest",
    )
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValidationError(f"SAT check {check_id} manifest schema_version must be 1")

    check_ids = manifest.get("check_ids")
    reference_ids = manifest.get("reference_ids", [])
    if (
        not isinstance(check_ids, list)
        or check_ids != sorted(set(check_ids))
        or check_id not in check_ids
        or not all(isinstance(value, str) and value for value in check_ids)
    ):
        raise ValidationError(
            f"SAT check {check_id} manifest check_ids must be sorted, unique, and include itself"
        )
    if (
        not isinstance(reference_ids, list)
        or reference_ids != sorted(set(reference_ids))
        or not all(isinstance(value, str) and value for value in reference_ids)
    ):
        raise ValidationError(
            f"SAT check {check_id} manifest reference_ids must be sorted and unique"
        )
    normalize_hash(str(manifest.get("subject_sha256", "")))
    statement = manifest.get("statement")
    if not isinstance(statement, dict):
        raise ValidationError(f"SAT check {check_id} manifest has no pinned statement")
    _verify_file(root, statement, label=f"SAT check {check_id} statement")
    type_contract = manifest.get("type_contract")
    if not isinstance(type_contract, dict):
        raise ValidationError(f"SAT check {check_id} manifest has no type_contract")
    for field in ("object", "scope", "normalization", "quantifiers", "conclusion"):
        if not isinstance(type_contract.get(field), str) or not type_contract[field].strip():
            raise ValidationError(
                f"SAT check {check_id} type_contract.{field} must be nonempty"
            )

    contract = manifest.get("sat_contract")
    if not isinstance(contract, dict):
        raise ValidationError(f"SAT check {check_id} manifest has no sat_contract")
    outcome = contract.get("outcome")
    if outcome not in SAT_OUTPUT_KIND_BY_OUTCOME:
        raise ValidationError(f"SAT check {check_id} outcome must be sat or unsat")
    expected_output_kind = SAT_OUTPUT_KIND_BY_OUTCOME[outcome]
    if contract.get("output_kind") != expected_output_kind:
        raise ValidationError(
            f"SAT check {check_id} outcome {outcome} requires output_kind "
            f"{expected_output_kind}"
        )
    if not isinstance(contract.get("output_format"), str) or not contract[
        "output_format"
    ].strip():
        raise ValidationError(f"SAT check {check_id} output_format must be nonempty")
    if contract.get("verifier_command") != item.get("command"):
        raise ValidationError(
            f"SAT check {check_id} verifier_command must equal the registered command"
        )
    success_pattern = item.get("required_stdout_regex")
    if (
        not isinstance(success_pattern, str)
        or not success_pattern
        or contract.get("success_pattern") != success_pattern
    ):
        raise ValidationError(
            f"SAT check {check_id} must bind its nonempty required_stdout_regex"
        )
    if int(item.get("required_exit_code", 0)) != 0:
        raise ValidationError(f"SAT check {check_id} required_exit_code must be zero")

    required_pins = {
        "sat_manifest": manifest_pin,
        "statement": statement,
    }
    for role in (
        "problem_input",
        "encoder",
        "instance",
        "producer",
        "machine_output",
        "decoder",
        "verifier",
    ):
        pin = contract.get(role)
        if not isinstance(pin, dict):
            raise ValidationError(f"SAT check {check_id} has no pinned {role}")
        _verify_file(root, pin, label=f"SAT check {check_id} {role}")
        required_pins[role] = pin
    registered_inputs = {
        _pin_identity(value)
        for value in item.get("inputs", [])
        if isinstance(value, dict)
    }
    missing_roles = sorted(
        role
        for role, pin in required_pins.items()
        if _pin_identity(pin) not in registered_inputs
    )
    if missing_roles:
        raise ValidationError(
            f"SAT check {check_id} does not pin all gate files as inputs: "
            + ", ".join(missing_roles)
        )
    command = item.get("command", [])
    command_bound_roles = {
        role
        for role in ("sat_manifest", "verifier")
        if str(required_pins[role].get("path", "")) not in command
    }
    if command_bound_roles:
        raise ValidationError(
            f"SAT check {check_id} verifier command does not receive: "
            + ", ".join(sorted(command_bound_roles))
        )


def _validate_check(root: Path, check_id: str, item: dict[str, Any], policy: dict[str, Any]) -> None:
    allowed = policy.get("allowed_check_kinds", sorted(SUPPORTED_CHECK_KINDS))
    if not isinstance(allowed, list) or not all(
        isinstance(value, str) and value in SUPPORTED_CHECK_KINDS for value in allowed
    ):
        raise ValidationError("policy.allowed_check_kinds is invalid")
    if item.get("kind") not in set(allowed):
        raise ValidationError(f"check {check_id} has invalid kind")
    command = item.get("command")
    if not isinstance(command, list) or not command or not all(
        isinstance(part, str) and part for part in command
    ):
        raise ValidationError(f"check {check_id}.command must be a nonempty string array")
    cwd = resolve_inside(root, item.get("cwd", "."), must_exist=True)
    if not cwd.is_dir():
        raise ValidationError(f"check {check_id} cwd is not a directory")
    _check_inputs(root, check_id, item, policy)
    _analytic_object_contract_policy(policy)
    _analytic_object_contract(root, check_id, item)
    if item.get("kind") == "sat":
        _validate_sat_check(root, check_id, item)
    _validate_semantic_interface(root, check_id, item, policy)
    assumptions = item.get("assumptions", [])
    allowed = set(policy.get("allowed_assumptions", []))
    if not isinstance(assumptions, list) or not all(isinstance(x, str) for x in assumptions):
        raise ValidationError(f"check {check_id}.assumptions must be a string array")
    disallowed = sorted(set(assumptions) - allowed)
    if disallowed:
        raise ValidationError(
            f"check {check_id} declares disallowed assumptions: {', '.join(disallowed)}"
        )


def _run_check(
    root: Path,
    check_id: str,
    item: dict[str, Any],
    *,
    paths: ProjectPaths | None = None,
) -> CheckReceipt:
    command = list(item["command"])
    cwd = resolve_inside(root, item.get("cwd", "."), must_exist=True)
    env = os.environ.copy()
    additions = item.get("env", {})
    if not isinstance(additions, dict) or not all(
        isinstance(key, str) and isinstance(value, str) for key, value in additions.items()
    ):
        raise ValidationError(f"check {check_id}.env must be a string map")
    env.update(additions)
    started = utc_now()

    formalization = item.get("kind") == "formalization" and paths is not None

    def execute() -> subprocess.CompletedProcess[bytes]:
        try:
            return run_process_tree(
                command,
                cwd=cwd,
                env=env,
                stdin=subprocess.DEVNULL,
                shell=False,
                capture_output=True,
                timeout=int(item.get("timeout_seconds", 600)),
                check=False,
                job_memory_limit_bytes=(
                    LEAN_MEMORY_MIB * 1024 * 1024 if formalization else None
                ),
            )
        except FileNotFoundError as exc:
            raise ValidationError(
                f"check {check_id} executable not found: {command[0]}"
            ) from exc
        except subprocess.TimeoutExpired as exc:
            raise ValidationError(f"check {check_id} exceeded its timeout") from exc

    if formalization:
        required_memory_mib = LEAN_MEMORY_MIB
        if paths is not None:
            policy = paths.config.get("policy", {})
            if not isinstance(policy, dict):
                raise ValidationError("config.policy must be an object")
            required_memory_mib = policy.get("lean_memory_mib", LEAN_MEMORY_MIB)
            if (
                not isinstance(required_memory_mib, int)
                or isinstance(required_memory_mib, bool)
                or required_memory_mib <= 0
                or required_memory_mib > LEAN_MEMORY_MIB
            ):
                raise ValidationError(
                    f"policy.lean_memory_mib must be an integer in 1..{LEAN_MEMORY_MIB}"
                )
        validate_lean_memory_cap(
            command,
            cwd=cwd,
            declared_mib=item.get("memory_mib"),
            required_mib=required_memory_mib,
        )
        completed = execute()
    else:
        completed = execute()
    stdout = completed.stdout
    stderr = completed.stderr
    stdout_text = stdout.decode("utf-8", errors="replace")
    stderr_text = stderr.decode("utf-8", errors="replace")
    required_exit = int(item.get("required_exit_code", 0))
    if completed.returncode != required_exit:
        raise ValidationError(
            f"check {check_id} exited {completed.returncode}, expected {required_exit}; "
            + bounded_output_tails(stdout_text, stderr_text)
        )
    required = item.get("required_stdout_regex")
    if required is not None and re.search(str(required), stdout_text, re.MULTILINE) is None:
        raise ValidationError(f"check {check_id} required stdout pattern was absent")
    forbidden = item.get("forbidden_output_regex")
    if forbidden is not None and re.search(
        str(forbidden), stdout_text + "\n" + stderr_text, re.MULTILINE
    ):
        raise ValidationError(f"check {check_id} produced forbidden output")
    if paths is not None:
        semantic_output = _run_semantic_interface_probe(root, check_id, item)
        if semantic_output:
            stdout += b"\n[proof-engine semantic interface]\n" + semantic_output
            stdout_text = stdout.decode("utf-8", errors="replace")
    finished = utc_now()
    return CheckReceipt(
        check_id=check_id,
        command=command,
        cwd=project_relative(root, cwd),
        started_at=started,
        finished_at=finished,
        exit_code=completed.returncode,
        stdout_sha256=sha256_bytes(stdout),
        stderr_sha256=sha256_bytes(stderr),
        stdout_tail=stdout_text[-4000:],
        stderr_tail=stderr_text[-4000:],
    )


def run_registered_check(
    paths: ProjectPaths,
    check_id: str,
    *,
    required_kind: str | None = None,
    command_override: list[str] | None = None,
) -> tuple[CheckReceipt, dict[str, Any]]:
    """Validate and execute one pinned check without replaying the whole project."""
    _, checks = _registry(paths.checks, "checks")
    item = checks.get(check_id)
    if item is None:
        raise ValidationError(f"unknown check: {check_id}")
    if required_kind is not None and item.get("kind") != required_kind:
        raise ValidationError(
            f"check {check_id} must have kind {required_kind}, got {item.get('kind')}"
        )
    policy = paths.config.get("policy", {})
    if not isinstance(policy, dict):
        raise ValidationError("config policy must be an object")
    _validate_check(paths.root, check_id, item, policy)
    executable = dict(item)
    if command_override is not None:
        if not command_override or not all(
            isinstance(part, str) and part for part in command_override
        ):
            raise ValidationError("check command override must be a nonempty string array")
        executable["command"] = list(command_override)
    if required_kind == "formalization":
        additions = dict(executable.get("env", {}))
        additions["PROOF_ENGINE_ENTITY_BUILD"] = "1"
        executable["env"] = additions
    return _run_check(paths.root, check_id, executable, paths=paths), item


def validate_registered_check_contract(
    paths: ProjectPaths,
    check_id: str,
    *,
    required_kind: str | None = None,
) -> dict[str, Any]:
    """Validate one registered check without executing its command."""

    _, checks = _registry(paths.checks, "checks")
    item = checks.get(check_id)
    if item is None:
        raise ValidationError(f"unknown check: {check_id}")
    if required_kind is not None and item.get("kind") != required_kind:
        raise ValidationError(
            f"check {check_id} must have kind {required_kind}, got {item.get('kind')}"
        )
    policy = paths.config.get("policy", {})
    if not isinstance(policy, dict):
        raise ValidationError("config policy must be an object")
    _validate_check(paths.root, check_id, item, policy)
    return item


def _verify_evidence_file(root: Path, item_id: str, item: dict[str, Any], label: str) -> None:
    path = item.get("evidence_path")
    digest = item.get("evidence_sha256")
    if not isinstance(path, str) or not isinstance(digest, str):
        raise ValidationError(f"{label} {item_id} must pin evidence_path and evidence_sha256")
    verified = _verify_file(root, {"path": path, "sha256": digest}, label=f"{label} {item_id}")
    require_nonempty_file(verified, label=f"{label} {item_id} evidence")


def _edge_evidence(edge: dict[str, Any], category: str) -> list[str]:
    evidence = edge.get("evidence", {})
    values = evidence.get(category, []) if isinstance(evidence, dict) else []
    if not isinstance(values, list) or not all(isinstance(x, str) for x in values):
        raise ValidationError(f"edge {edge['id']} evidence.{category} must be a string array")
    return values


def _requirements(edge: dict[str, Any], policy: dict[str, Any]) -> dict[str, bool]:
    defaults = policy.get("required_evidence", {})
    local = edge.get("requirements", {})
    if not isinstance(defaults, dict) or not isinstance(local, dict):
        raise ValidationError(f"edge {edge['id']} requirements are malformed")
    keys = ("references", "checks", "bindings", "strengths", "scopes", "resources", "routes")
    return {key: bool(local.get(key, defaults.get(key, True))) for key in keys}


def _validate_binding_semantic_interfaces(
    root: Path,
    *,
    binding_id: str,
    binding: dict[str, Any],
    edge: dict[str, Any],
    check_ids: list[str],
    reference_ids: list[str],
    checks: dict[str, dict[str, Any]],
    references: dict[str, dict[str, Any]],
    reference_contracts: dict[str, dict[str, Any]],
) -> None:
    expected_subject_sha256 = assertion_subject_sha256(
        _positive_edge_assertion_subject(edge)
    )
    for check_id in check_ids:
        check = checks[check_id]
        loaded = _semantic_manifest(root, check_id, check)
        if loaded is None:
            continue
        _, manifest = loaded
        if normalize_hash(str(manifest.get("subject_sha256", ""))) != expected_subject_sha256:
            raise ValidationError(
                f"binding {binding_id} semantic interface for {check_id} "
                "binds another edge subject"
            )
        if manifest.get("statement") != binding["statement"]:
            raise ValidationError(
                f"binding {binding_id} semantic interface for {check_id} binds another statement"
            )
        if manifest.get("check_ids") != sorted(check_ids):
            raise ValidationError(
                f"binding {binding_id} semantic interface for {check_id} does not cover exact checks"
            )
        if manifest.get("reference_ids") != sorted(reference_ids):
            raise ValidationError(
                f"binding {binding_id} semantic interface for {check_id} does not cover exact references"
            )
        interface = manifest["semantic_interface"]
        if interface.get("output_claim_id") != edge["output"]:
            raise ValidationError(
                f"binding {binding_id} semantic interface for {check_id} binds another output claim"
            )
        if check.get("kind") == "sat":
            if interface.get("input_claim_ids") != sorted(edge["inputs"]):
                raise ValidationError(
                    f"binding {binding_id} SAT interface does not bind exact input claims"
                )
            if reference_ids:
                raise ValidationError(
                    f"binding {binding_id} SAT interface may not replace theorem references "
                    "with an untyped finite computation"
                )
            continue
        declared_inputs = [
            value.get("claim_id")
            for value in interface.get("input_claims", [])
            if isinstance(value, dict)
        ]
        if declared_inputs != sorted(edge["inputs"]):
            raise ValidationError(
                f"binding {binding_id} Lean interface does not bind exact input claims"
            )
        axiom_by_reference = {
            value["reference_id"]: value
            for value in interface.get("reference_axioms", [])
        }
        semantic_interface_pin = interface["interface"]
        check_inputs = {
            _pin_identity(value)
            for value in check.get("inputs", [])
            if isinstance(value, dict)
        }
        for reference_id in reference_ids:
            contract = reference_contracts.get(reference_id)
            if contract is None or not isinstance(contract.get("lean_axiom"), dict):
                raise ValidationError(
                    f"binding {binding_id} reference {reference_id} has no typed Lean axiom"
                )
            contract_axiom = contract["lean_axiom"]
            manifest_axiom = axiom_by_reference.get(reference_id)
            expected_axiom = {
                "reference_id": reference_id,
                "axiom_fqn": contract_axiom.get("fqn"),
                "expected_type_fqn": contract_axiom.get("expected_type_fqn"),
            }
            if manifest_axiom != expected_axiom:
                raise ValidationError(
                    f"binding {binding_id} reference {reference_id} Lean axiom drifted"
                )
            if contract_axiom.get("interface_module") != interface.get("interface_module"):
                raise ValidationError(
                    f"binding {binding_id} reference {reference_id} uses another interface module"
                )
            if contract_axiom.get("interface") != semantic_interface_pin:
                raise ValidationError(
                    f"binding {binding_id} reference {reference_id} uses another interface file"
                )
            supporting_pins = [
                references[reference_id].get("contract"),
                contract.get("source_extract"),
                contract_axiom.get("interface"),
            ]
            review = contract.get("review")
            if isinstance(review, dict):
                supporting_pins.append(review.get("artifact"))
            if any(
                not isinstance(pin, dict) or _pin_identity(pin) not in check_inputs
                for pin in supporting_pins
            ):
                raise ValidationError(
                    f"binding {binding_id} reference {reference_id} semantic source files "
                    f"are not all pinned by check {check_id}"
                )


def _kernel_formalization_interface(
    root: Path,
    *,
    edge: dict[str, Any],
    checks: dict[str, dict[str, Any]],
) -> tuple[str, dict[str, Any]]:
    matching: list[tuple[str, dict[str, Any]]] = []
    for check_id in _edge_evidence(edge, "checks"):
        check = checks.get(check_id)
        if not isinstance(check, dict) or check.get("kind") != "formalization":
            continue
        loaded = _semantic_manifest(root, check_id, check)
        if loaded is None:
            continue
        interface = loaded[1].get("semantic_interface")
        if (
            isinstance(interface, dict)
            and interface.get("kind") == "lean-endpoint"
            and interface.get("output_claim_id") == edge.get("output")
        ):
            matching.append((check_id, interface))
    if len(matching) != 1:
        raise ValidationError(
            f"edge {edge.get('id')} strict kernel composition requires exactly "
            "one bound formalization semantic endpoint"
        )
    return matching[0]


def kernel_composition_contract_for_edge(
    paths: ProjectPaths,
    *,
    graph: dict[str, Any],
    edge: dict[str, Any],
    checks: dict[str, dict[str, Any]],
    entity_id: str,
) -> dict[str, Any]:
    """Build the exact graph-edge to existing Lean-kernel closure contract."""

    check_id, interface = _kernel_formalization_interface(
        paths.root,
        edge=edge,
        checks=checks,
    )
    from .lean_graph import build_graph_kernel_composition_contract

    return build_graph_kernel_composition_contract(
        paths,
        graph=graph,
        edge=edge,
        entity_id=entity_id,
        formalization_check_id=check_id,
        semantic_interface=interface,
    )


def _required_transition_check_ids(
    *,
    graph: dict[str, Any],
    edge: dict[str, Any],
    kernel_contract: dict[str, Any] | None,
) -> set[str]:
    """Return the current edge-local checks a receipt must still cover.

    Historical receipts may contain additional project-wide checks that were
    required when the transition ran.  Later unrelated graph growth must not
    invalidate that earned edge, while its own positive assertion, declared
    evidence, and directly consumed root assertions remain current obligations.
    """

    result = set(_edge_evidence(edge, "checks"))
    result.update(_machine_assertion_check_ids(edge))
    claims = claim_index(graph)
    roots = set(graph.get("root_claim_ids", []))
    for claim_id in edge.get("inputs", []):
        if (
            isinstance(claim_id, str)
            and claim_id in roots
            and claim_id in claims
        ):
            result.update(_machine_assertion_check_ids(claims[claim_id]))
    if isinstance(kernel_contract, dict):
        for row in kernel_contract.get("input_claims", []):
            if not isinstance(row, dict):
                continue
            claim_id = row.get("claim_id")
            if (
                isinstance(claim_id, str)
                and claim_id in roots
                and claim_id in claims
            ):
                result.update(_machine_assertion_check_ids(claims[claim_id]))
        formalization_check_id = kernel_contract.get("formalization_check_id")
        if isinstance(formalization_check_id, str):
            result.discard(formalization_check_id)
    return result


def _validate_earned_transition_receipts(
    paths: ProjectPaths,
    *,
    graph: dict[str, Any],
    checks: dict[str, dict[str, Any]],
    kernel_composition_by_edge: dict[str, dict[str, Any]],
    required: bool,
) -> set[str]:
    config = getattr(paths, "config", {})
    policy = config.get("policy", {}) if isinstance(config, dict) else {}
    if not isinstance(policy, dict):
        raise ValidationError("config.policy must be an object")
    validated: set[str] = set()
    for edge in graph["edges"]:
        if edge.get("status") != "earned":
            continue
        raw_path = edge.get("transition_receipt")
        raw_sha256 = edge.get("transition_receipt_sha256")
        if not isinstance(raw_path, str) or not raw_path:
            if required:
                raise ValidationError(
                    f"earned edge {edge['id']} has no transition receipt"
                )
            continue
        receipt_path = resolve_inside(
            paths.engine_dir, raw_path, must_exist=True
        )
        receipt_sha256 = sha256_file(receipt_path)
        if not isinstance(raw_sha256, str):
            if required:
                raise ValidationError(
                    f"earned edge {edge['id']} has no transition receipt hash"
                )
            continue
        elif normalize_hash(raw_sha256) != receipt_sha256:
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt hash drifted"
            )
        receipt = load_json(receipt_path)
        if (
            not isinstance(receipt, dict)
            or receipt.get("schema_version") != 1
            or receipt.get("kind") != "earned-transition-receipt"
            or receipt.get("edge_id") != edge["id"]
        ):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt is malformed"
            )
        kernel_contract = kernel_composition_by_edge.get(edge["id"])
        _validate_kernel_composition_trust_boundary(
            policy,
            edge_id=edge["id"],
            contract=kernel_contract,
        )
        v261_fields = {
            "machine_check_contract_sha256s",
            "positive_assertion_evidence_sha256",
            "required_machine_check_ids",
        }
        if not v261_fields.issubset(receipt):
            if required:
                raise ValidationError(
                    f"earned edge {edge['id']} transition receipt predates the "
                    "exact v2.6.1 trust contract"
                )
            continue
        if (
            receipt.get("earned_at") != edge.get("earned_at")
            or receipt.get("earned_edge_contract_sha256")
            != edge_review_contract_sha256(edge)
        ):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt binds another "
                "earned contract"
            )
        machine_receipts = receipt.get("machine_check_receipts")
        if not isinstance(machine_receipts, list):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt has no machine receipt array"
            )
        parsed_receipts: list[CheckReceipt] = []
        for machine_receipt in machine_receipts:
            parsed = CheckReceipt.from_json(machine_receipt)
            parsed_receipts.append(parsed)
        actual_check_ids = [item.check_id for item in parsed_receipts]
        if actual_check_ids != sorted(set(actual_check_ids)):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt machine check ids "
                "must be sorted and unique"
            )
        minimum_check_ids = _required_transition_check_ids(
            graph=graph,
            edge=edge,
            kernel_contract=kernel_contract,
        )
        if not minimum_check_ids.issubset(actual_check_ids):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt is missing current "
                "edge-local machine checks: "
                + ", ".join(sorted(minimum_check_ids - set(actual_check_ids)))
            )
        recorded_required_ids = receipt.get("required_machine_check_ids")
        if recorded_required_ids != actual_check_ids:
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt does not seal its "
                "exact executed check set"
            )
        contract_sha256s = receipt.get("machine_check_contract_sha256s")
        if (
            not isinstance(contract_sha256s, dict)
            or sorted(contract_sha256s) != actual_check_ids
        ):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt does not seal the "
                "exact executed check contracts"
            )
        for check_id, digest in contract_sha256s.items():
            normalize_hash(str(digest))
        missing_current_checks = sorted(minimum_check_ids - set(checks))
        if missing_current_checks:
            raise ValidationError(
                f"earned edge {edge['id']} current required checks disappeared: "
                + ", ".join(missing_current_checks)
            )
        parsed_by_id = {
            receipt.check_id: receipt for receipt in parsed_receipts
        }
        drifted_execution_contracts: list[str] = []
        for check_id in sorted(minimum_check_ids):
            check = checks[check_id]
            expected_cwd = project_relative(
                paths.root,
                resolve_inside(
                    paths.root,
                    check.get("cwd", "."),
                    must_exist=True,
                ),
            )
            parsed_receipt = parsed_by_id[check_id]
            if (
                parsed_receipt.command != check.get("command")
                or parsed_receipt.cwd != expected_cwd
                or parsed_receipt.exit_code
                != int(check.get("required_exit_code", 0))
            ):
                drifted_execution_contracts.append(check_id)
        if drifted_execution_contracts:
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt execution contracts "
                "drifted: "
                + ", ".join(drifted_execution_contracts)
            )
        drifted_current_checks = sorted(
            check_id
            for check_id in minimum_check_ids
            if contract_sha256s.get(check_id) != sha256_json(checks[check_id])
        )
        if drifted_current_checks:
            raise ValidationError(
                f"earned edge {edge['id']} current required check contracts drifted: "
                + ", ".join(drifted_current_checks)
            )
        assertion_evidence = edge.get("assertion_evidence")
        expected_assertion_evidence_sha256 = (
            sha256_json(assertion_evidence)
            if isinstance(assertion_evidence, dict)
            else None
        )
        if (
            receipt.get("positive_assertion_evidence_sha256")
            != expected_assertion_evidence_sha256
        ):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt positive assertion "
                "evidence drifted"
            )
        assurance = receipt.get("assurance")
        if (
            not isinstance(assurance, dict)
            or assurance.get("machine_verification") != "verified"
        ):
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt does not attest "
                "verified machine evidence"
            )
        if receipt.get("kernel_composition") != kernel_contract:
            raise ValidationError(
                f"earned edge {edge['id']} transition receipt kernel composition "
                "drifted"
            )
        validated.add(edge["id"])
    return validated


def _policy_reduced_reasons(
    policy: dict[str, Any],
    *,
    semantic_policy: dict[str, Any],
    kernel_policy: dict[str, Any],
) -> list[str]:
    """Describe explicit trust-policy reductions that limit assurance labels."""

    reasons: list[str] = []
    if semantic_policy["mode"] != "enforce":
        reasons.append(f"semantic-interface:{semantic_policy['mode']}")
    if kernel_policy["mode"] != "enforce":
        reasons.append(f"kernel-composition:{kernel_policy['mode']}")

    definition_policy = policy.get("definition_gate_policy")
    definition_mode = (
        definition_policy.get("mode", "enforce")
        if isinstance(definition_policy, dict)
        else "enforce"
    )
    if definition_mode != "enforce":
        reasons.append(f"definition-gate:{definition_mode}")
    if isinstance(definition_policy, dict) and definition_mode == "enforce":
        required_edges = definition_policy.get(
            "required_edge_statuses", ["candidate", "earned"]
        )
        required_routes = definition_policy.get(
            "required_route_statuses", ["candidate", "earned"]
        )
        if not {"candidate", "earned"}.issubset(set(required_edges)):
            reasons.append("definition-gate:reduced-edge-statuses")
        if not {"candidate", "earned"}.issubset(set(required_routes)):
            reasons.append("definition-gate:reduced-route-statuses")

    assertions = _assertion_evidence_policies(policy)
    strict_modes = {
        "root": {"declared-input", "machine"},
        "positive": {"machine"},
        "negative": {"machine"},
    }
    for polarity, (required, modes) in assertions.items():
        if not required:
            reasons.append(f"assertion-{polarity}:optional")
        elif not modes.issubset(strict_modes[polarity]):
            reasons.append(f"assertion-{polarity}:weaker-mode")
    return sorted(set(reasons))


def _validate_bindings(
    root: Path,
    bindings: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
    references: dict[str, Any],
    reference_contracts: dict[str, dict[str, Any]],
    checks: dict[str, Any],
    reachable: set[str],
    *,
    require_source: bool,
    require_reference_contracts: bool,
) -> None:
    for binding_id, item in bindings.items():
        edge_id = item.get("edge_id")
        if edge_id not in edges:
            raise ValidationError(f"binding {binding_id} references unknown edge {edge_id}")
        edge = edges[edge_id]
        if item.get("claim_id") != edge["output"]:
            raise ValidationError(f"binding {binding_id} does not bind the edge output claim")
        bound_names = ["object", "statement"]
        if require_source or "source" in item:
            bound_names.append("source")
        for name in bound_names:
            part = item.get(name)
            if not isinstance(part, dict):
                raise ValidationError(f"binding {binding_id}.{name} is missing")
            verified = _verify_file(root, part, label=f"binding {binding_id} {name}")
            require_binding_artifact(verified, role=name, label=f"binding {binding_id} {name}")
        reference_ids = item.get("reference_ids")
        check_ids = item.get("check_ids")
        if not isinstance(reference_ids, list) or not all(
            isinstance(value, str) for value in reference_ids
        ):
            raise ValidationError(f"binding {binding_id}.reference_ids is malformed")
        if not isinstance(check_ids, list) or not all(
            isinstance(value, str) for value in check_ids
        ):
            raise ValidationError(f"binding {binding_id}.check_ids is malformed")
        if not check_ids:
            raise ValidationError(f"binding {binding_id} has no check_ids")
        for ref_id in reference_ids:
            if ref_id not in references:
                raise ValidationError(f"binding {binding_id} has unknown reference {ref_id}")
        for check_id in check_ids:
            if check_id not in checks:
                raise ValidationError(f"binding {binding_id} has unknown check {check_id}")
        _validate_binding_semantic_interfaces(
            root,
            binding_id=binding_id,
            binding=item,
            edge=edge,
            check_ids=check_ids,
            reference_ids=reference_ids,
            checks=checks,
            references=references,
            reference_contracts=reference_contracts,
        )
        contract_manifest_pin = item.get("reference_contract_manifest")
        contract_bound_files: set[tuple[str, str]] = set()
        if (
            require_reference_contracts
            and reference_ids
            and not isinstance(contract_manifest_pin, dict)
        ):
            raise ValidationError(
                f"binding {binding_id} has no reference_contract_manifest"
            )
        if contract_manifest_pin is not None:
            if not isinstance(contract_manifest_pin, dict):
                raise ValidationError(
                    f"binding {binding_id}.reference_contract_manifest is malformed"
                )
            manifest_path = _verify_file(
                root,
                contract_manifest_pin,
                label=f"binding {binding_id} reference contract manifest",
            )
            manifest = load_json(manifest_path)
            if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
                raise ValidationError(
                    f"binding {binding_id} reference contract manifest schema_version must be 1"
                )
            if manifest.get("binding_id") != binding_id:
                raise ValidationError(
                    f"binding {binding_id} reference contract manifest binds another binding"
                )
            mappings = manifest.get("references")
            if not isinstance(mappings, list):
                raise ValidationError(
                    f"binding {binding_id} reference contract manifest references must be an array"
                )
            mapping_index: dict[str, dict[str, Any]] = {}
            for number, mapping in enumerate(mappings):
                if not isinstance(mapping, dict):
                    raise ValidationError(
                        f"binding {binding_id} reference contract mapping {number} is malformed"
                    )
                ref_id = mapping.get("reference_id")
                if not isinstance(ref_id, str) or not ref_id or ref_id in mapping_index:
                    raise ValidationError(
                        f"binding {binding_id} reference contract mapping ids are malformed"
                    )
                mapping_index[ref_id] = mapping
            if set(mapping_index) != set(reference_ids):
                raise ValidationError(
                    f"binding {binding_id} reference contracts do not exactly cover its references"
                )
            for ref_id, mapping in mapping_index.items():
                contract = reference_contracts.get(ref_id)
                if contract is None:
                    raise ValidationError(f"reference {ref_id} has no source-signature contract")
                contract_pin = references[ref_id].get("contract", {})
                expected_contract_sha = normalize_hash(str(contract_pin.get("sha256", "")))
                if normalize_hash(str(mapping.get("contract_sha256", ""))) != expected_contract_sha:
                    raise ValidationError(
                        f"binding {binding_id} reference {ref_id} contract hash drifted"
                    )
                requirement_mappings = mapping.get("requirement_mappings")
                if not isinstance(requirement_mappings, list):
                    raise ValidationError(
                        f"binding {binding_id} reference {ref_id} requirement_mappings must be an array"
                    )
                by_requirement: dict[str, dict[str, Any]] = {}
                for number, requirement_mapping in enumerate(requirement_mappings):
                    if not isinstance(requirement_mapping, dict):
                        raise ValidationError(
                            f"binding {binding_id} reference {ref_id} requirement mapping {number} is malformed"
                        )
                    requirement_id = requirement_mapping.get("requirement_id")
                    if (
                        not isinstance(requirement_id, str)
                        or not requirement_id
                        or requirement_id in by_requirement
                    ):
                        raise ValidationError(
                            f"binding {binding_id} reference {ref_id} requirement mapping ids are malformed"
                        )
                    by_requirement[requirement_id] = requirement_mapping
                required_ids = {entry["id"] for entry in contract["requirements"]}
                if set(by_requirement) != required_ids:
                    raise ValidationError(
                        f"binding {binding_id} reference {ref_id} does not cover the exact source requirements"
                    )
                source_statements = {
                    entry["id"]: entry["statement"] for entry in contract["requirements"]
                }
                for requirement_id, requirement_mapping in by_requirement.items():
                    mode = requirement_mapping.get("mode")
                    if mode not in {"exact", "stronger", "bridge"}:
                        raise ValidationError(
                            f"binding {binding_id} reference {ref_id} requirement {requirement_id} has invalid mode"
                        )
                    consumer_clause = requirement_mapping.get("consumer_clause")
                    review = requirement_mapping.get("review")
                    if not isinstance(consumer_clause, str) or not consumer_clause.strip():
                        raise ValidationError(
                            f"binding {binding_id} reference {ref_id} requirement {requirement_id} has no consumer_clause"
                        )
                    if not isinstance(review, str) or not review.strip():
                        raise ValidationError(
                            f"binding {binding_id} reference {ref_id} requirement {requirement_id} has no review"
                        )
                    bridge_claim_id = requirement_mapping.get("bridge_claim_id")
                    if mode == "exact":
                        if consumer_clause != source_statements[requirement_id]:
                            raise ValidationError(
                                f"binding {binding_id} reference {ref_id} requirement {requirement_id} is not text-exact"
                            )
                        if bridge_claim_id is not None:
                            raise ValidationError(
                                f"binding {binding_id} reference {ref_id} exact requirement {requirement_id} declares a bridge"
                            )
                    elif mode == "stronger":
                        if bridge_claim_id is not None:
                            raise ValidationError(
                                f"binding {binding_id} reference {ref_id} stronger requirement {requirement_id} declares a bridge"
                            )
                    else:
                        if not isinstance(bridge_claim_id, str) or bridge_claim_id not in reachable:
                            raise ValidationError(
                                f"binding {binding_id} reference {ref_id} requirement {requirement_id} bridge is not already reachable"
                            )
                contract_bound_files.add(
                    (str(references[ref_id]["path"]), normalize_hash(str(references[ref_id]["sha256"])))
                )
                contract_bound_files.add(
                    (str(contract_pin["path"]), expected_contract_sha)
                )
            contract_bound_files.add(
                (
                    str(contract_manifest_pin["path"]),
                    normalize_hash(str(contract_manifest_pin["sha256"])),
                )
            )
        bound_files = {
            (str(item[name]["path"]), normalize_hash(str(item[name]["sha256"])))
            for name in bound_names
        }
        bound_files.update(contract_bound_files)
        covered = False
        for check_id in check_ids:
            check = checks[check_id]
            if check.get("kind") == "sat":
                sat_manifest_pin = check["sat_manifest"]
                sat_manifest_path = _verify_file(
                    root,
                    sat_manifest_pin,
                    label=f"binding {binding_id} SAT manifest",
                )
                sat_manifest = load_json(sat_manifest_path)
                expected_subject_sha256 = assertion_subject_sha256(
                    _positive_edge_assertion_subject(edge)
                )
                if (
                    normalize_hash(str(sat_manifest.get("subject_sha256", "")))
                    != expected_subject_sha256
                ):
                    raise ValidationError(
                        f"binding {binding_id} SAT manifest binds another edge subject"
                    )
                if sat_manifest.get("statement") != item["statement"]:
                    raise ValidationError(
                        f"binding {binding_id} SAT manifest does not bind the exact statement"
                    )
                if sat_manifest.get("check_ids") != sorted(check_ids):
                    raise ValidationError(
                        f"binding {binding_id} SAT manifest does not bind the exact checks"
                    )
                if sat_manifest.get("reference_ids") != sorted(reference_ids):
                    raise ValidationError(
                        f"binding {binding_id} SAT manifest does not bind the exact references"
                    )
            check_inputs = {
                (str(input_item.get("path", "")), normalize_hash(str(input_item.get("sha256", ""))))
                for input_item in check.get("inputs", [])
                if isinstance(input_item, dict)
            }
            if bound_files.issubset(check_inputs):
                covered = True
                break
        if not covered:
            bound_label = "proof object and statement"
            if "source" in bound_names:
                bound_label += " and canonical source"
            raise ValidationError(
                f"binding {binding_id} {bound_label} are not jointly pinned "
                "by any declared checker"
            )


def _validate_strengths(
    root: Path,
    strengths: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
    claims: dict[str, dict[str, Any]],
) -> None:
    for strength_id, item in strengths.items():
        edge_id = item.get("edge_id")
        if edge_id not in edges:
            raise ValidationError(f"strength {strength_id} references unknown edge {edge_id}")
        edge = edges[edge_id]
        if item.get("input_claim_ids") != edge["inputs"]:
            raise ValidationError(f"strength {strength_id} input claims do not exactly match the edge")
        if item.get("output_claim_id") != edge["output"]:
            raise ValidationError(f"strength {strength_id} output claim does not match the edge")
        expected_inputs = {
            claim_id: assertion_subject_sha256(claims[claim_id])
            for claim_id in edge["inputs"]
        }
        if item.get("input_claim_sha256s") != expected_inputs:
            raise ValidationError(f"strength {strength_id} input claim semantics drifted")
        expected_output = assertion_subject_sha256(claims[edge["output"]])
        if item.get("output_claim_sha256") != expected_output:
            raise ValidationError(f"strength {strength_id} output claim semantics drifted")
        if item.get("mode") not in {"exact", "stronger"}:
            raise ValidationError(f"strength {strength_id} mode must be exact or stronger")
        _verify_evidence_file(root, strength_id, item, "strength")


def _validate_scopes(
    root: Path,
    scopes: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
    claims: dict[str, dict[str, Any]],
    target_claim: str,
) -> None:
    for scope_id, item in scopes.items():
        edge_id = item.get("edge_id")
        if edge_id not in edges:
            raise ValidationError(f"scope {scope_id} references unknown edge {edge_id}")
        edge = edges[edge_id]
        expected_output = assertion_subject_sha256(claims[edge["output"]])
        if item.get("output_claim_sha256") != expected_output:
            raise ValidationError(f"scope {scope_id} output claim semantics drifted")
        expected = sha256_bytes(edge["acceptance"].encode("utf-8"))
        actual = normalize_hash(str(item.get("acceptance_sha256", "")))
        if expected != actual:
            raise ValidationError(f"scope {scope_id} acceptance contract drifted")
        classification = item.get("classification")
        if classification not in {"direct-target", "supporting", "nontarget"}:
            raise ValidationError(f"scope {scope_id} has invalid classification")
        is_direct = edge["output"] == target_claim
        if is_direct and classification != "direct-target":
            raise ValidationError(f"scope {scope_id} underclassifies a direct-target edge")
        if is_direct and item.get("allow_direct_target") is not True:
            raise ValidationError(f"scope {scope_id} does not permit direct-target export")
        if not is_direct and item.get("allow_direct_target") is not False:
            raise ValidationError(f"scope {scope_id} grants unnecessary direct-target permission")
        if "target_preserved" in item:
            if item.get("target_preserved") is not True:
                raise ValidationError(
                    f"scope {scope_id} does not preserve the original object, "
                    "assumptions, quantifiers, normalization, and conclusion"
                )
        elif not isinstance(item.get("harder_than_parent"), bool):
            raise ValidationError(
                f"scope {scope_id} must record target_preserved or the legacy "
                "harder_than_parent review field"
            )
        if (
            "surrogate_substitution" in item
            and item.get("surrogate_substitution") is not False
        ):
            raise ValidationError(
                f"scope {scope_id} substitutes another mathematical target"
            )
        if not isinstance(item.get("reviewer"), str) or not item["reviewer"].strip():
            raise ValidationError(f"scope {scope_id} has no reviewer")
        _verify_evidence_file(root, scope_id, item, "scope")


def _fraction(value: Any, label: str) -> Fraction:
    try:
        result = Fraction(str(value))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValidationError(f"{label} is not an exact rational value") from exc
    return result


def _validate_positive_check_kind_policy(
    *,
    edge_id: str,
    check_ids: list[str],
    checks: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> None:
    required_check_kinds = policy.get("positive_required_check_kinds", [])
    if not isinstance(required_check_kinds, list) or not all(
        isinstance(value, str) and value in SUPPORTED_CHECK_KINDS
        for value in required_check_kinds
    ):
        raise ValidationError("policy.positive_required_check_kinds is invalid")
    required_any_check_kinds = policy.get("positive_required_any_check_kinds", [])
    if not isinstance(required_any_check_kinds, list) or not all(
        isinstance(value, str) and value in SUPPORTED_CHECK_KINDS
        for value in required_any_check_kinds
    ):
        raise ValidationError("policy.positive_required_any_check_kinds is invalid")
    present_check_kinds = {checks[check_id].get("kind") for check_id in check_ids}
    missing_check_kinds = sorted(set(required_check_kinds) - present_check_kinds)
    if missing_check_kinds:
        raise ValidationError(
            f"edge {edge_id} lacks required positive check kinds: "
            + ", ".join(missing_check_kinds)
        )
    if required_any_check_kinds and present_check_kinds.isdisjoint(
        required_any_check_kinds
    ):
        raise ValidationError(
            f"edge {edge_id} needs at least one positive check kind from: "
            + ", ".join(sorted(required_any_check_kinds))
        )


def _validate_resources(
    root: Path,
    payload: dict[str, Any],
    edges: dict[str, dict[str, Any]],
    prospective_edge: str | None,
) -> None:
    resources = payload.get("resources")
    consumptions = payload.get("consumptions")
    if not isinstance(resources, list) or not isinstance(consumptions, list):
        raise ValidationError("resources.json must contain resources and consumptions arrays")
    resource_index: dict[str, dict[str, Any]] = {}
    for item in resources:
        resource_id = item.get("id") if isinstance(item, dict) else None
        if not isinstance(resource_id, str) or not resource_id or resource_id in resource_index:
            raise ValidationError("resource ids must be nonempty and unique")
        if _fraction(item.get("capacity"), f"resource {resource_id} capacity") <= 0:
            raise ValidationError(f"resource {resource_id} capacity must be positive")
        resource_index[resource_id] = item
    seen_ids: set[str] = set()
    seen_unique: set[str] = set()
    totals: dict[str, Fraction] = {resource_id: Fraction(0) for resource_id in resource_index}
    active_edges = {
        edge_id
        for edge_id, edge in edges.items()
        if edge["status"] == "earned" or edge_id == prospective_edge
    }
    for item in consumptions:
        consumption_id = item.get("id") if isinstance(item, dict) else None
        if not isinstance(consumption_id, str) or not consumption_id or consumption_id in seen_ids:
            raise ValidationError("consumption ids must be nonempty and unique")
        seen_ids.add(consumption_id)
        edge_id = item.get("edge_id")
        resource_id = item.get("resource_id")
        if edge_id not in edges or resource_id not in resource_index:
            raise ValidationError(f"consumption {consumption_id} references unknown edge/resource")
        amount = _fraction(item.get("amount"), f"consumption {consumption_id} amount")
        if amount <= 0:
            raise ValidationError(f"consumption {consumption_id} amount must be positive")
        unique = item.get("unique_key")
        if not isinstance(unique, str) or not unique:
            raise ValidationError(f"consumption {consumption_id} has no unique_key")
        if edge_id in active_edges:
            if unique in seen_unique:
                raise ValidationError(f"resource unique_key is consumed twice: {unique}")
            seen_unique.add(unique)
            totals[resource_id] += amount
        _verify_evidence_file(root, consumption_id, item, "consumption")
    for resource_id, total in totals.items():
        capacity = _fraction(resource_index[resource_id]["capacity"], "capacity")
        if total > capacity:
            raise ValidationError(
                f"resource {resource_id} overspent: {total} > {capacity}"
            )


def _validate_routes(
    root: Path,
    routes: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
    required_fields: list[str],
    *,
    require_lineage: bool,
) -> None:
    if not isinstance(require_lineage, bool):
        raise ValidationError("policy.require_route_lineage must be boolean")
    fingerprints: dict[tuple[str, ...], str] = {}
    predecessors_by_route: dict[str, list[str]] = {}
    for route_id, item in routes.items():
        edge_id = item.get("edge_id")
        if edge_id not in edges:
            raise ValidationError(f"route {route_id} references unknown edge {edge_id}")
        if item.get("status") not in {
            "unclaimed",
            "active",
            "candidate",
            "earned",
            "retired",
            "superseded",
        }:
            raise ValidationError(f"route {route_id} has invalid status")
        fingerprint = item.get("fingerprint")
        if not isinstance(fingerprint, dict):
            raise ValidationError(f"route {route_id} has no fingerprint")
        values: list[str] = []
        for field_name in required_fields:
            value = fingerprint.get(field_name)
            if not isinstance(value, str) or not value.strip():
                raise ValidationError(f"route {route_id} fingerprint lacks {field_name}")
            values.append(value.strip())
        key = tuple(values)
        if key in fingerprints:
            raise ValidationError(
                f"duplicate route fingerprint: {route_id} and {fingerprints[key]}"
            )
        fingerprints[key] = route_id
        if item["status"] in {"retired", "superseded"} and not str(
            item.get("reason", "")
        ).strip():
            raise ValidationError(f"route {route_id} has no negative-evidence reason")
        lineage_declared = (
            "lineage_kind" in item or "predecessor_route_ids" in item
        )
        if require_lineage and not lineage_declared:
            raise ValidationError(f"route {route_id} has no explicit lineage")
        if lineage_declared:
            kind = item.get("lineage_kind")
            if kind not in {"root", "child", "rollback", "merge", "alternative"}:
                raise ValidationError(f"route {route_id} has invalid lineage_kind")
            predecessors = item.get("predecessor_route_ids")
            if not isinstance(predecessors, list) or not all(
                isinstance(value, str) and value.strip() for value in predecessors
            ):
                raise ValidationError(
                    f"route {route_id}.predecessor_route_ids must be a string array"
                )
            if predecessors != sorted(set(predecessors)):
                raise ValidationError(
                    f"route {route_id}.predecessor_route_ids must be sorted and unique"
                )
            if route_id in predecessors:
                raise ValidationError(f"route {route_id} cannot precede itself")
            if kind == "root" and predecessors:
                raise ValidationError(f"root route {route_id} has predecessors")
            if kind != "root" and not predecessors:
                raise ValidationError(f"non-root route {route_id} has no predecessors")
            if kind == "merge" and len(predecessors) < 2:
                raise ValidationError(
                    f"merge route {route_id} needs at least two predecessors"
                )
            predecessors_by_route[route_id] = predecessors
        _verify_evidence_file(root, route_id, item, "route")

    for route_id, predecessors in predecessors_by_route.items():
        for predecessor_id in predecessors:
            predecessor = routes.get(predecessor_id)
            if predecessor is None:
                raise ValidationError(
                    f"route {route_id} has unknown predecessor {predecessor_id}"
                )
            if predecessor.get("edge_id") != routes[route_id].get("edge_id"):
                raise ValidationError(
                    f"route {route_id} and predecessor {predecessor_id} belong to different edges"
                )

    colours = {route_id: 0 for route_id in routes}

    def visit(route_id: str) -> None:
        colours[route_id] = 1
        for predecessor_id in predecessors_by_route.get(route_id, []):
            if colours[predecessor_id] == 1:
                raise ValidationError(
                    f"route lineage contains a directed cycle through {predecessor_id}"
                )
            if colours[predecessor_id] == 0:
                visit(predecessor_id)
        colours[route_id] = 2

    for route_id in routes:
        if colours[route_id] == 0:
            visit(route_id)


def _sorted_unique_strings(value: Any, label: str, *, nonempty: bool = True) -> list[str]:
    if not isinstance(value, list) or not all(
        isinstance(item, str) and item.strip() for item in value
    ):
        raise ValidationError(f"{label} must be a string array")
    normalized = [item.strip() for item in value]
    if normalized != sorted(set(normalized)):
        raise ValidationError(f"{label} must be sorted and unique")
    if nonempty and not normalized:
        raise ValidationError(f"{label} must not be empty")
    return normalized


def _analytic_integrity_policy(policy: dict[str, Any]) -> dict[str, Any]:
    raw = policy.get("analytic_integrity_policy", {"mode": "off"})
    if not isinstance(raw, dict):
        raise ValidationError("policy.analytic_integrity_policy must be an object")
    mode = raw.get("mode", "off")
    if mode not in {"off", "enforce"}:
        raise ValidationError(
            "policy.analytic_integrity_policy.mode must be off or enforce"
        )
    edge_ids = _sorted_unique_strings(
        raw.get("required_edge_ids", []),
        "policy.analytic_integrity_policy.required_edge_ids",
        nonempty=False,
    )
    statuses = _sorted_unique_strings(
        raw.get("required_route_statuses", ["active", "candidate", "earned"]),
        "policy.analytic_integrity_policy.required_route_statuses",
    )
    allowed_statuses = {"active", "candidate", "earned"}
    if not set(statuses) <= allowed_statuses:
        raise ValidationError(
            "policy.analytic_integrity_policy.required_route_statuses may contain "
            "only active, candidate, or earned"
        )
    require_predicate_transitions = raw.get(
        "require_predicate_transition_ledger", False
    )
    if not isinstance(require_predicate_transitions, bool):
        raise ValidationError(
            "policy.analytic_integrity_policy."
            "require_predicate_transition_ledger must be boolean"
        )
    require_scoped_output_evidence = raw.get(
        "require_scoped_analytic_output_evidence", False
    )
    if not isinstance(require_scoped_output_evidence, bool):
        raise ValidationError(
            "policy.analytic_integrity_policy."
            "require_scoped_analytic_output_evidence must be boolean"
        )
    require_bilateral_predicate_transitions = raw.get(
        "require_bilateral_predicate_transition_ledger", False
    )
    if not isinstance(require_bilateral_predicate_transitions, bool):
        raise ValidationError(
            "policy.analytic_integrity_policy."
            "require_bilateral_predicate_transition_ledger must be boolean"
        )
    minimum_target_bindings_raw = raw.get("minimum_target_bindings", [])
    if not isinstance(minimum_target_bindings_raw, list):
        raise ValidationError(
            "policy.analytic_integrity_policy.minimum_target_bindings must be an array"
        )
    minimum_target_bindings: list[dict[str, Any]] = []
    minimum_target_edge_ids: list[str] = []
    for number, binding in enumerate(minimum_target_bindings_raw, start=1):
        binding_label = (
            "policy.analytic_integrity_policy.minimum_target_bindings"
            f"[{number}]"
        )
        if not isinstance(binding, dict):
            raise ValidationError(f"{binding_label} must be an object")
        edge_id = binding.get("edge_id")
        cap_definition_id = binding.get("cap_definition_id")
        if not isinstance(edge_id, str) or not edge_id.strip():
            raise ValidationError(f"{binding_label}.edge_id must be nonempty")
        if not isinstance(cap_definition_id, str) or not cap_definition_id.strip():
            raise ValidationError(
                f"{binding_label}.cap_definition_id must be nonempty"
            )
        edge_id = edge_id.strip()
        cap_definition_id = cap_definition_id.strip()
        forbidden_definition_ids = _sorted_unique_strings(
            binding.get("forbidden_definition_ids", []),
            f"{binding_label}.forbidden_definition_ids",
            nonempty=False,
        )
        minimum_target_edge_ids.append(edge_id)
        minimum_target_bindings.append(
            {
                "edge_id": edge_id,
                "cap_definition_id": cap_definition_id,
                "forbidden_definition_ids": forbidden_definition_ids,
            }
        )
    if minimum_target_edge_ids != sorted(set(minimum_target_edge_ids)):
        raise ValidationError(
            "policy.analytic_integrity_policy.minimum_target_bindings must be "
            "sorted by unique edge_id"
        )
    return {
        "mode": mode,
        "required_edge_ids": edge_ids,
        "required_route_statuses": statuses,
        "require_predicate_transition_ledger": require_predicate_transitions,
        "require_scoped_analytic_output_evidence": require_scoped_output_evidence,
        "require_bilateral_predicate_transition_ledger": (
            require_bilateral_predicate_transitions
        ),
        "minimum_target_bindings": minimum_target_bindings,
    }


def _analytic_definition_ids(
    value: Any,
    label: str,
    definitions: dict[str, dict[str, Any]],
    *,
    nonempty: bool = True,
) -> list[str]:
    values = _sorted_unique_strings(value, label, nonempty=nonempty)
    unknown = [definition_id for definition_id in values if definition_id not in definitions]
    if unknown:
        raise ValidationError(f"{label} references unknown definitions: {', '.join(unknown)}")
    return values


def _analytic_check_ids(
    value: Any,
    label: str,
    checks: dict[str, dict[str, Any]],
    *,
    nonempty: bool = True,
) -> list[str]:
    values = _sorted_unique_strings(value, label, nonempty=nonempty)
    unknown = [check_id for check_id in values if check_id not in checks]
    if unknown:
        raise ValidationError(f"{label} references unknown checks: {', '.join(unknown)}")
    return values


def _analytic_definition_id(
    value: Any,
    label: str,
    definitions: dict[str, dict[str, Any]],
) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"{label} must be a definition id")
    value = value.strip()
    if value not in definitions:
        raise ValidationError(f"{label} references unknown definition {value}")
    return value


def _analytic_check_produces(
    *,
    checks: dict[str, dict[str, Any]],
    check_id: str,
    definition_id: str,
    require_full_producer_scope: bool,
) -> bool:
    outputs = _sorted_unique_strings(
        checks[check_id].get("analytic_output_definition_ids", []),
        f"check {check_id}.analytic_output_definition_ids",
        nonempty=False,
    )
    if definition_id not in outputs:
        return False
    scope = checks[check_id].get("analytic_output_evidence_scope")
    if scope is not None and scope not in {"support-only", "full-producer"}:
        raise ValidationError(
            f"check {check_id}.analytic_output_evidence_scope must be "
            "support-only or full-producer"
        )
    return not require_full_producer_scope or scope == "full-producer"


def _validate_analytic_integrity_manifest(
    *,
    route_id: str,
    route: dict[str, Any],
    manifest: dict[str, Any],
    definitions: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    require_predicate_transitions: bool = False,
    require_scoped_output_evidence: bool = False,
    require_bilateral_predicate_transitions: bool = False,
) -> None:
    label = f"analytic integrity manifest for route {route_id}"
    if manifest.get("schema_version") != 1:
        raise ValidationError(f"{label} schema_version must be 1")
    if manifest.get("route_id") != route_id:
        raise ValidationError(f"{label} route_id mismatch")

    _analytic_definition_ids(
        manifest.get("object_definition_ids"),
        f"{label}.object_definition_ids",
        definitions,
    )
    _analytic_definition_ids(
        manifest.get("normalizer_definition_ids"),
        f"{label}.normalizer_definition_ids",
        definitions,
    )
    _analytic_check_ids(
        manifest.get("auxiliary_check_ids", []),
        f"{label}.auxiliary_check_ids",
        checks,
        nonempty=False,
    )

    parameter_roles = manifest.get("parameter_roles")
    if not isinstance(parameter_roles, list) or not parameter_roles:
        raise ValidationError(f"{label}.parameter_roles must be a nonempty array")
    symbols: set[str] = set()
    role_names: set[str] = set()
    for number, role in enumerate(parameter_roles, start=1):
        role_label = f"{label}.parameter_roles[{number}]"
        if not isinstance(role, dict):
            raise ValidationError(f"{role_label} must be an object")
        symbol = role.get("symbol")
        role_name = role.get("role")
        if not isinstance(symbol, str) or not symbol.strip():
            raise ValidationError(f"{role_label}.symbol must be nonempty")
        if not isinstance(role_name, str) or not role_name.strip():
            raise ValidationError(f"{role_label}.role must be nonempty")
        symbol = symbol.strip()
        role_name = role_name.strip()
        if symbol in symbols:
            raise ValidationError(
                f"{label} reuses parameter symbol {symbol}; use distinct role-bound "
                "symbols and an explicit bridge definition"
            )
        if role_name in role_names:
            raise ValidationError(f"{label} repeats parameter role {role_name}")
        symbols.add(symbol)
        role_names.add(role_name)
        _analytic_definition_id(
            role.get("definition_id"), f"{role_label}.definition_id", definitions
        )

    principal = manifest.get("principal_transition")
    if not isinstance(principal, dict):
        raise ValidationError(f"{label}.principal_transition must be an object")
    source_objects = _analytic_definition_ids(
        principal.get("source_object_definition_ids"),
        f"{label}.principal_transition.source_object_definition_ids",
        definitions,
    )
    target_objects = _analytic_definition_ids(
        principal.get("target_object_definition_ids"),
        f"{label}.principal_transition.target_object_definition_ids",
        definitions,
    )
    principal_mode = principal.get("mode")
    if principal_mode not in {"preserved", "recomputed"}:
        raise ValidationError(
            f"{label}.principal_transition.mode must be preserved or recomputed"
        )
    if principal_mode == "preserved" and source_objects != target_objects:
        raise ValidationError(
            f"{label} changes the analytic object but claims to preserve its principal"
        )
    normalization_id = _analytic_definition_id(
        principal.get("normalization_definition_id"),
        f"{label}.principal_transition.normalization_definition_id",
        definitions,
    )
    normalization_checks = _analytic_check_ids(
        principal.get("normalization_check_ids"),
        f"{label}.principal_transition.normalization_check_ids",
        checks,
    )

    predicate_transitions = manifest.get("predicate_transitions")
    if require_predicate_transitions and (
        not isinstance(predicate_transitions, list) or not predicate_transitions
    ):
        raise ValidationError(
            f"{label}.predicate_transitions must be a nonempty array"
        )
    if predicate_transitions is not None:
        if not isinstance(predicate_transitions, list):
            raise ValidationError(f"{label}.predicate_transitions must be an array")
        transition_ids: list[str] = []
        for number, transition in enumerate(predicate_transitions, start=1):
            transition_label = f"{label}.predicate_transitions[{number}]"
            if not isinstance(transition, dict):
                raise ValidationError(f"{transition_label} must be an object")
            transition_id = transition.get("id")
            if not isinstance(transition_id, str) or not transition_id.strip():
                raise ValidationError(f"{transition_label}.id must be nonempty")
            transition_ids.append(transition_id.strip())
            bilateral_keys = {
                "source_actual_predicate_definition_ids",
                "source_principal_predicate_definition_ids",
                "target_actual_predicate_definition_ids",
                "target_principal_predicate_definition_ids",
            }
            uses_bilateral = bool(bilateral_keys & set(transition))
            if require_bilateral_predicate_transitions and not uses_bilateral:
                raise ValidationError(
                    f"{transition_label} must use the bilateral source/target x "
                    "actual/principal predicate ledger"
                )
            if uses_bilateral:
                missing_bilateral = sorted(bilateral_keys - set(transition))
                if missing_bilateral:
                    raise ValidationError(
                        f"{transition_label} has incomplete bilateral predicate ledger: "
                        + ", ".join(missing_bilateral)
                    )
                legacy_keys = {
                    "actual_predicate_definition_ids",
                    "principal_predicate_definition_ids",
                }
                if legacy_keys & set(transition):
                    raise ValidationError(
                        f"{transition_label} mixes bilateral and legacy predicate fields"
                    )
                source_actual_ids = _analytic_definition_ids(
                    transition.get("source_actual_predicate_definition_ids"),
                    f"{transition_label}.source_actual_predicate_definition_ids",
                    definitions,
                )
                source_principal_ids = _analytic_definition_ids(
                    transition.get("source_principal_predicate_definition_ids"),
                    f"{transition_label}.source_principal_predicate_definition_ids",
                    definitions,
                )
                target_actual_ids = _analytic_definition_ids(
                    transition.get("target_actual_predicate_definition_ids"),
                    f"{transition_label}.target_actual_predicate_definition_ids",
                    definitions,
                )
                target_principal_ids = _analytic_definition_ids(
                    transition.get("target_principal_predicate_definition_ids"),
                    f"{transition_label}.target_principal_predicate_definition_ids",
                    definitions,
                )
                if source_actual_ids != source_principal_ids:
                    raise ValidationError(
                        f"{transition_label} source actual/principal predicates are not paired"
                    )
                if target_actual_ids != target_principal_ids:
                    raise ValidationError(
                        f"{transition_label} target actual/principal predicates are not paired"
                    )
                actual_ids = source_actual_ids
                principal_ids = target_actual_ids
            else:
                actual_ids = _analytic_definition_ids(
                    transition.get("actual_predicate_definition_ids"),
                    f"{transition_label}.actual_predicate_definition_ids",
                    definitions,
                )
                principal_ids = _analytic_definition_ids(
                    transition.get("principal_predicate_definition_ids"),
                    f"{transition_label}.principal_predicate_definition_ids",
                    definitions,
                )
            transition_mode = transition.get("mode")
            if transition_mode not in {"preserved", "enlarged", "restricted"}:
                raise ValidationError(
                    f"{transition_label}.mode must be preserved, enlarged, or restricted"
                )
            evidence_ids = _analytic_check_ids(
                transition.get("evidence_check_ids", []),
                f"{transition_label}.evidence_check_ids",
                checks,
                nonempty=transition_mode != "preserved",
            )
            if transition_mode == "preserved":
                if actual_ids != principal_ids:
                    raise ValidationError(
                        f"{transition_label} changes a predicate but claims preservation"
                    )
                if (
                    transition.get("principal_difference_definition_id") is not None
                    or transition.get("principal_difference_status") is not None
                ):
                    raise ValidationError(
                        f"{transition_label} preserved predicate declares a principal difference"
                    )
                continue
            difference_id = _analytic_definition_id(
                transition.get("principal_difference_definition_id"),
                f"{transition_label}.principal_difference_definition_id",
                definitions,
            )
            difference_status = transition.get("principal_difference_status")
            if difference_status not in {"open", "proved"}:
                raise ValidationError(
                    f"{transition_label}.principal_difference_status must be open or proved"
                )
            if (
                route.get("status") in {"candidate", "earned"}
                and difference_status != "proved"
            ):
                raise ValidationError(
                    f"route {route_id} cannot be {route.get('status')} with open "
                    f"principal difference {difference_id}"
                )
            if difference_status == "proved":
                if not any(
                    _analytic_check_produces(
                        checks=checks,
                        check_id=check_id,
                        definition_id=difference_id,
                        require_full_producer_scope=require_scoped_output_evidence,
                    )
                    for check_id in evidence_ids
                ):
                    raise ValidationError(
                        f"{transition_label} proved principal difference {difference_id} "
                        "has no full-producer evidence check"
                    )
        if transition_ids != sorted(set(transition_ids)):
            raise ValidationError(
                f"{label}.predicate_transitions ids must be sorted and unique"
            )

    strength = manifest.get("strength_transition")
    if not isinstance(strength, dict):
        raise ValidationError(f"{label}.strength_transition must be an object")
    input_target = _analytic_definition_id(
        strength.get("input_target_definition_id"),
        f"{label}.strength_transition.input_target_definition_id",
        definitions,
    )
    output_target = _analytic_definition_id(
        strength.get("output_target_definition_id"),
        f"{label}.strength_transition.output_target_definition_id",
        definitions,
    )
    strength_mode = strength.get("mode")
    if strength_mode not in {"identity", "weakened", "strengthened"}:
        raise ValidationError(
            f"{label}.strength_transition.mode must be identity, weakened, or strengthened"
        )
    if strength_mode == "identity" and input_target != output_target:
        raise ValidationError(f"{label} changes the target but claims identity strength")
    if strength_mode != "identity":
        _analytic_definition_id(
            strength.get("transport_definition_id"),
            f"{label}.strength_transition.transport_definition_id",
            definitions,
        )
        _analytic_check_ids(
            strength.get("transport_check_ids"),
            f"{label}.strength_transition.transport_check_ids",
            checks,
        )

    normalizer_relation = manifest.get("normalizer_relation")
    if not isinstance(normalizer_relation, dict):
        raise ValidationError(f"{label}.normalizer_relation must be an object")
    normalizer_mode = normalizer_relation.get("mode")
    if normalizer_mode not in {"exact", "asymptotic-with-error"}:
        raise ValidationError(
            f"{label}.normalizer_relation.mode must be exact or asymptotic-with-error"
        )
    _analytic_definition_id(
        normalizer_relation.get("relation_definition_id"),
        f"{label}.normalizer_relation.relation_definition_id",
        definitions,
    )
    _analytic_check_ids(
        normalizer_relation.get("relation_check_ids"),
        f"{label}.normalizer_relation.relation_check_ids",
        checks,
    )
    if normalizer_mode == "asymptotic-with-error":
        _analytic_definition_id(
            normalizer_relation.get("error_definition_id"),
            f"{label}.normalizer_relation.error_definition_id",
            definitions,
        )
    elif normalizer_relation.get("error_definition_id") is not None:
        raise ValidationError(f"{label} exact normalizer relation declares an error object")

    cap = manifest.get("analytic_cap")
    if not isinstance(cap, dict):
        raise ValidationError(f"{label}.analytic_cap must be an object")
    cap_id = _analytic_definition_id(
        cap.get("cap_definition_id"),
        f"{label}.analytic_cap.cap_definition_id",
        definitions,
    )
    producer_kind = cap.get("producer_kind")
    if producer_kind not in {
        "conditional-consumer",
        "literature-translation",
        "premise-free",
    }:
        raise ValidationError(f"{label}.analytic_cap.producer_kind is invalid")
    producer_checks = _analytic_check_ids(
        cap.get("producer_check_ids", []),
        f"{label}.analytic_cap.producer_check_ids",
        checks,
        nonempty=producer_kind != "conditional-consumer",
    )
    if route.get("status") in {"candidate", "earned"} and producer_kind == "conditional-consumer":
        raise ValidationError(
            f"route {route_id} cannot be {route.get('status')} with only a conditional analytic consumer"
        )
    if (
        route.get("status") in {"candidate", "earned"}
        and producer_kind != "premise-free"
    ):
        raise ValidationError(
            f"route {route_id} cannot be {route.get('status')} with analytic producer "
            f"kind {producer_kind}; positive credit requires a premise-free producer"
        )

    assumption_ledger = manifest.get("assumption_ledger")
    if producer_kind != "conditional-consumer" and not isinstance(
        assumption_ledger, dict
    ):
        raise ValidationError(
            f"{label}.assumption_ledger is required for every analytic producer"
        )
    if assumption_ledger is not None:
        if not isinstance(assumption_ledger, dict):
            raise ValidationError(f"{label}.assumption_ledger must be an object")
        assumption_inventory_id = _analytic_definition_id(
            assumption_ledger.get("inventory_definition_id"),
            f"{label}.assumption_ledger.inventory_definition_id",
            definitions,
        )
        assumption_inventory_checks = _analytic_check_ids(
            assumption_ledger.get("inventory_check_ids"),
            f"{label}.assumption_ledger.inventory_check_ids",
            checks,
        )
        for check_id in assumption_inventory_checks:
            outputs = _sorted_unique_strings(
                checks[check_id].get("analytic_output_definition_ids", []),
                f"check {check_id}.analytic_output_definition_ids",
                nonempty=False,
            )
            if assumption_inventory_id not in outputs:
                raise ValidationError(
                    f"analytic assumption inventory check {check_id} does not "
                    f"declare output {assumption_inventory_id}"
                )
        assumption_terms = assumption_ledger.get("terms")
        if not isinstance(assumption_terms, list):
            raise ValidationError(
                f"{label}.assumption_ledger.terms must be an array"
            )
        seen_assumption_ids: set[str] = set()
        for number, term in enumerate(assumption_terms, start=1):
            term_label = f"{label}.assumption_ledger.terms[{number}]"
            if not isinstance(term, dict):
                raise ValidationError(f"{term_label} must be an object")
            obligation_id = _analytic_definition_id(
                term.get("obligation_definition_id"),
                f"{term_label}.obligation_definition_id",
                definitions,
            )
            if obligation_id in seen_assumption_ids:
                raise ValidationError(
                    f"{label}.assumption_ledger repeats {obligation_id}"
                )
            seen_assumption_ids.add(obligation_id)
            assumption_status = term.get("status")
            if assumption_status not in {"open", "reference-gated", "discharged"}:
                raise ValidationError(
                    f"{term_label}.status must be open, reference-gated, or discharged"
                )
            if (
                route.get("status") in {"candidate", "earned"}
                and assumption_status != "discharged"
            ):
                raise ValidationError(
                    f"route {route_id} cannot be {route.get('status')} with analytic "
                    f"assumption {obligation_id} in status {assumption_status}"
                )
            if assumption_status == "discharged":
                discharge_id = _analytic_definition_id(
                    term.get("discharge_definition_id"),
                    f"{term_label}.discharge_definition_id",
                    definitions,
                )
                discharge_checks = _analytic_check_ids(
                    term.get("discharge_check_ids"),
                    f"{term_label}.discharge_check_ids",
                    checks,
                )
                for check_id in discharge_checks:
                    outputs = _sorted_unique_strings(
                        checks[check_id].get("analytic_output_definition_ids", []),
                        f"check {check_id}.analytic_output_definition_ids",
                        nonempty=False,
                    )
                    if discharge_id not in outputs:
                        raise ValidationError(
                            f"analytic assumption discharge check {check_id} does not "
                            f"declare output {discharge_id}"
                        )
            elif (
                term.get("discharge_definition_id") is not None
                or term.get("discharge_check_ids") is not None
            ):
                raise ValidationError(
                    f"{term_label} declares discharge metadata without discharged status"
                )

    error_ledger = manifest.get("error_ledger")
    if not isinstance(error_ledger, dict):
        raise ValidationError(f"{label}.error_ledger must be an object")
    error_inventory_id = _analytic_definition_id(
        error_ledger.get("inventory_definition_id"),
        f"{label}.error_ledger.inventory_definition_id",
        definitions,
    )
    inventory_checks = _analytic_check_ids(
        error_ledger.get("inventory_check_ids"),
        f"{label}.error_ledger.inventory_check_ids",
        checks,
    )
    for check_id in inventory_checks:
        outputs = _sorted_unique_strings(
            checks[check_id].get("analytic_output_definition_ids", []),
            f"check {check_id}.analytic_output_definition_ids",
            nonempty=False,
        )
        if error_inventory_id not in outputs:
            raise ValidationError(
                f"analytic error inventory check {check_id} does not declare output "
                f"{error_inventory_id}"
            )
    error_terms = error_ledger.get("terms")
    if not isinstance(error_terms, list):
        raise ValidationError(f"{label}.error_ledger.terms must be an array")
    seen_error_ids: set[str] = set()
    for number, term in enumerate(error_terms, start=1):
        term_label = f"{label}.error_ledger.terms[{number}]"
        if not isinstance(term, dict):
            raise ValidationError(f"{term_label} must be an object")
        error_id = _analytic_definition_id(
            term.get("definition_id"), f"{term_label}.definition_id", definitions
        )
        if error_id in seen_error_ids:
            raise ValidationError(f"{label}.error_ledger repeats {error_id}")
        seen_error_ids.add(error_id)
        error_status = term.get("status")
        if error_status not in {"open", "produced", "absorbed"}:
            raise ValidationError(
                f"{term_label}.status must be open, produced, or absorbed"
            )
        error_checks = _analytic_check_ids(
            term.get("producer_check_ids", []),
            f"{term_label}.producer_check_ids",
            checks,
            nonempty=error_status in {"produced", "absorbed"},
        )
        if (
            route.get("status") in {"candidate", "earned"}
            and error_status != "absorbed"
        ):
            raise ValidationError(
                f"route {route_id} cannot be {route.get('status')} with unabsorbed "
                f"analytic error {error_id} in status {error_status}"
            )
        for check_id in error_checks:
            outputs = _sorted_unique_strings(
                checks[check_id].get("analytic_output_definition_ids", []),
                f"check {check_id}.analytic_output_definition_ids",
                nonempty=False,
            )
            if error_id not in outputs:
                raise ValidationError(
                    f"analytic error producer check {check_id} does not declare output {error_id}"
                )
        if error_status == "absorbed":
            absorption_id = _analytic_definition_id(
                term.get("absorption_definition_id"),
                f"{term_label}.absorption_definition_id",
                definitions,
            )
            absorption_checks = _analytic_check_ids(
                term.get("absorption_check_ids"),
                f"{term_label}.absorption_check_ids",
                checks,
            )
            for check_id in absorption_checks:
                outputs = _sorted_unique_strings(
                    checks[check_id].get("analytic_output_definition_ids", []),
                    f"check {check_id}.analytic_output_definition_ids",
                    nonempty=False,
                )
                if absorption_id not in outputs:
                    raise ValidationError(
                        f"analytic error absorption check {check_id} does not declare output {absorption_id}"
                    )
        elif (
            term.get("absorption_definition_id") is not None
            or term.get("absorption_check_ids") is not None
        ):
            raise ValidationError(
                f"{term_label} declares absorption metadata without absorbed status"
            )

    required_outputs = {cap_id, normalization_id}
    for check_id in sorted(set(producer_checks + normalization_checks)):
        outputs = _sorted_unique_strings(
            checks[check_id].get("analytic_output_definition_ids", []),
            f"check {check_id}.analytic_output_definition_ids",
            nonempty=False,
        )
        missing = sorted(required_outputs - set(outputs))
        if check_id in producer_checks and cap_id not in outputs:
            raise ValidationError(
                f"analytic producer check {check_id} does not declare cap output {cap_id}"
            )
        if check_id in normalization_checks and normalization_id not in outputs:
            raise ValidationError(
                f"principal normalization check {check_id} does not declare output {normalization_id}"
            )


def _validate_minimum_target_binding(
    *,
    route_id: str,
    route: dict[str, Any],
    manifest: dict[str, Any],
    binding: dict[str, Any],
) -> None:
    minimum_label = f"analytic integrity manifest for route {route_id} minimum target"
    cap = manifest.get("analytic_cap")
    strength = manifest.get("strength_transition")
    if not isinstance(cap, dict) or not isinstance(strength, dict):
        raise ValidationError(
            f"{minimum_label} requires analytic_cap and strength_transition"
        )
    required_cap = binding["cap_definition_id"]
    if cap.get("cap_definition_id") != required_cap:
        raise ValidationError(
            f"{minimum_label} must use canonical cap {required_cap}; "
            f"got {cap.get('cap_definition_id')}"
        )
    if strength.get("output_target_definition_id") != required_cap:
        raise ValidationError(
            f"{minimum_label} strength output must be canonical target "
            f"{required_cap}; got {strength.get('output_target_definition_id')}"
        )
    object_ids = _sorted_unique_strings(
        manifest.get("object_definition_ids", []),
        f"{minimum_label}.object_definition_ids",
        nonempty=False,
    )
    forbidden = sorted(set(object_ids) & set(binding["forbidden_definition_ids"]))
    if forbidden:
        raise ValidationError(
            f"{minimum_label} consumes forbidden stronger-child definitions: "
            + ", ".join(forbidden)
        )


def _validate_analytic_route_integrity(
    root: Path,
    *,
    routes: dict[str, dict[str, Any]],
    edges: dict[str, dict[str, Any]],
    definitions: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> tuple[int, set[str]]:
    configured = _analytic_integrity_policy(policy)
    if configured["mode"] == "off":
        return 0, set()
    required_edges = set(configured["required_edge_ids"])
    required_statuses = set(configured["required_route_statuses"])
    minimum_target_bindings = {
        binding["edge_id"]: binding
        for binding in configured["minimum_target_bindings"]
    }
    validated = 0
    referenced_check_ids: set[str] = set()
    for route_id, route in routes.items():
        if route.get("status") not in required_statuses:
            continue
        if required_edges and route.get("edge_id") not in required_edges:
            continue
        pin = route.get("analytic_integrity_manifest")
        if not isinstance(pin, dict):
            raise ValidationError(
                f"positive analytic route {route_id} has no analytic_integrity_manifest"
            )
        path = pin.get("path")
        digest = pin.get("sha256")
        if not isinstance(path, str) or not isinstance(digest, str):
            raise ValidationError(
                f"route {route_id}.analytic_integrity_manifest must pin path and sha256"
            )
        _verify_file(root, pin, label=f"route {route_id} analytic integrity manifest")
        resolved = resolve_inside(root, path, must_exist=True)
        manifest = load_json(resolved)
        if not isinstance(manifest, dict):
            raise ValidationError(
                f"analytic integrity manifest for route {route_id} must be an object"
            )
        minimum_binding = minimum_target_bindings.get(route.get("edge_id"))
        if minimum_binding is not None:
            _validate_minimum_target_binding(
                route_id=route_id,
                route=route,
                manifest=manifest,
                binding=minimum_binding,
            )
        _validate_analytic_integrity_manifest(
            route_id=route_id,
            route=route,
            manifest=manifest,
            definitions=definitions,
            checks=checks,
            require_predicate_transitions=configured[
                "require_predicate_transition_ledger"
            ],
            require_scoped_output_evidence=configured[
                "require_scoped_analytic_output_evidence"
            ],
            require_bilateral_predicate_transitions=configured[
                "require_bilateral_predicate_transition_ledger"
            ],
        )
        referenced_check_ids.update(_analytic_referenced_check_ids(manifest))
        validated += 1
    unknown_edges = sorted(required_edges - set(edges))
    if unknown_edges:
        raise ValidationError(
            "policy.analytic_integrity_policy.required_edge_ids references unknown edges: "
            + ", ".join(unknown_edges)
        )
    return validated, referenced_check_ids


def _analytic_referenced_check_ids(value: Any) -> set[str]:
    """Collect every check ledger field after the manifest has been validated."""

    result: set[str] = set()
    if isinstance(value, dict):
        for key, nested in value.items():
            if key.endswith("_check_ids") and isinstance(nested, list):
                result.update(item for item in nested if isinstance(item, str) and item)
            else:
                result.update(_analytic_referenced_check_ids(nested))
    elif isinstance(value, list):
        for nested in value:
            result.update(_analytic_referenced_check_ids(nested))
    return result


def _validate_branch_exhaustion(
    root: Path,
    graph: dict[str, Any],
    routes: dict[str, dict[str, Any]],
    *,
    required: bool,
) -> tuple[int, int]:
    """Keep route failure local unless exact branch coverage is certified."""
    if not isinstance(required, bool):
        raise ValidationError("policy.require_branch_exhaustion must be boolean")

    edges = {edge["id"]: edge for edge in graph["edges"]}
    incoming: dict[str, list[str]] = {claim["id"]: [] for claim in graph["claims"]}
    routes_by_edge: dict[str, list[str]] = {edge_id: [] for edge_id in edges}
    for edge in graph["edges"]:
        incoming[edge["output"]].append(edge["id"])
    for route_id, route in routes.items():
        routes_by_edge[route["edge_id"]].append(route_id)
        if route["status"] in {"unclaimed", "retired", "superseded"}:
            attached = _edge_evidence(edges[route["edge_id"]], "routes")
            if route_id in attached:
                raise ValidationError(
                    f"non-positive route {route_id} remains attached as positive edge evidence"
                )

    edge_certificates = 0
    for edge_id, edge in edges.items():
        certificate = edge.get("exhaustion")
        if edge["status"] == "retired" and required and certificate is None:
            raise ValidationError(
                f"retired edge {edge_id} has no all-route exhaustion certificate; "
                "retire the failed route instead"
            )
        if certificate is None:
            continue
        edge_certificates += 1
        expected = sorted(routes_by_edge[edge_id])
        covered = certificate["covered_route_ids"]
        if covered != expected:
            raise ValidationError(
                f"edge {edge_id} exhaustion does not exactly cover registered routes"
            )
        if not expected:
            raise ValidationError(
                f"edge {edge_id} exhaustion covers no registered route"
            )
        live = [
            route_id
            for route_id in expected
            if routes[route_id]["status"] not in {"retired", "superseded"}
        ]
        if live:
            raise ValidationError(
                f"edge {edge_id} exhaustion includes live routes: {', '.join(live)}"
            )
        _verify_evidence_file(root, edge_id, certificate, "edge exhaustion")

    reachable = reachable_claims(graph)
    claim_certificates = 0
    for claim in graph["claims"]:
        claim_id = claim["id"]
        certificate = claim.get("exhaustion")
        if certificate is None:
            continue
        claim_certificates += 1
        if claim_id in reachable:
            raise ValidationError(f"reachable claim {claim_id} may not be exhausted")
        expected = sorted(incoming[claim_id])
        covered = certificate["covered_incoming_edge_ids"]
        if covered != expected:
            raise ValidationError(
                f"claim {claim_id} exhaustion does not exactly cover incoming edges"
            )
        if not expected:
            raise ValidationError(f"claim {claim_id} exhaustion covers no incoming edge")
        live = [edge_id for edge_id in expected if edges[edge_id]["status"] != "retired"]
        if live:
            raise ValidationError(
                f"claim {claim_id} exhaustion includes non-retired edges: {', '.join(live)}"
            )
        _verify_evidence_file(root, claim_id, certificate, "claim exhaustion")

    return edge_certificates, claim_certificates


def _require_ids(
    edge: dict[str, Any],
    category: str,
    registry: dict[str, Any],
    required: bool,
) -> list[str]:
    ids = _edge_evidence(edge, category)
    if required and not ids:
        raise ValidationError(f"edge {edge['id']} has no {category} evidence")
    unknown = [item_id for item_id in ids if item_id not in registry]
    if unknown:
        raise ValidationError(
            f"edge {edge['id']} has unknown {category}: {', '.join(unknown)}"
        )
    return ids


def _validate_attribution_policy(
    graph: dict[str, Any],
    references: dict[str, dict[str, Any]],
    policy: dict[str, Any],
) -> None:
    required = policy.get("require_attribution", False)
    if not isinstance(required, bool):
        raise ValidationError("policy.require_attribution must be a boolean")
    subjects = [
        *((f"claim {item['id']}", item) for item in graph["claims"]),
        *((f"edge {item['id']}", item) for item in graph["edges"]),
    ]
    for label, subject in subjects:
        attribution = subject.get("attribution")
        if attribution is None:
            if required:
                raise ValidationError(f"{label} has no attribution")
            continue
        unknown = [
            reference_id
            for reference_id in attribution["source_reference_ids"]
            if reference_id not in references
        ]
        if unknown:
            raise ValidationError(
                f"{label}.attribution has unknown source references: "
                + ", ".join(unknown)
            )


def assertion_subject_sha256(subject: dict[str, Any]) -> str:
    """Hash an asserted subject without its recursively self-binding evidence."""

    return sha256_json(
        {
            key: value
            for key, value in subject.items()
            if key not in {"assertion_evidence", "refresh_history"}
        }
    )


ASSERTION_EVIDENCE_MODES = {
    "declared-input",
    "machine",
    "reference-gate",
    "reviewed-artifact",
}


def _assertion_evidence_policies(
    policy: dict[str, Any],
) -> dict[str, tuple[bool, set[str]]]:
    """Normalize legacy all-or-nothing and current polarity-aware policies."""

    configured = policy.get("assertion_evidence_policy")
    legacy = policy.get("strict_assertion_evidence")
    if configured is not None and legacy is not None:
        raise ValidationError(
            "configure assertion_evidence_policy or legacy strict_assertion_evidence, not both"
        )
    if configured is None:
        if legacy is None:
            return {
                "root": (True, {"declared-input", "machine"}),
                "positive": (True, {"machine"}),
                "negative": (True, {"machine"}),
            }
        if not isinstance(legacy, bool):
            raise ValidationError("policy.strict_assertion_evidence must be boolean")
        return {
            "root": (legacy, {"declared-input", "machine", "reference-gate"}),
            "positive": (legacy, {"machine"}),
            "negative": (legacy, {"machine", "reviewed-artifact"}),
        }
    if not isinstance(configured, dict):
        raise ValidationError("policy.assertion_evidence_policy must be an object")
    result: dict[str, tuple[bool, set[str]]] = {}
    modes_by_polarity = {
        "root": {"declared-input", "machine", "reference-gate"},
        "positive": {"machine"},
        "negative": {"machine", "reviewed-artifact"},
    }
    for polarity in ("root", "positive", "negative"):
        item = configured.get(polarity)
        if not isinstance(item, dict):
            raise ValidationError(
                f"policy.assertion_evidence_policy.{polarity} must be an object"
            )
        required = item.get("required")
        modes = item.get("allowed_modes")
        if not isinstance(required, bool):
            raise ValidationError(
                f"policy.assertion_evidence_policy.{polarity}.required must be boolean"
            )
        if (
            not isinstance(modes, list)
            or modes != sorted(set(modes))
            or not all(
                isinstance(mode, str) and mode in modes_by_polarity[polarity]
                for mode in modes
            )
        ):
            raise ValidationError(
                f"policy.assertion_evidence_policy.{polarity}.allowed_modes must be "
                "a sorted unique subset of "
                + ", ".join(sorted(modes_by_polarity[polarity]))
            )
        if required and not modes:
            raise ValidationError(
                f"policy.assertion_evidence_policy.{polarity} requires at least one mode"
            )
        result[polarity] = (required, set(modes))
    return result


def assertion_evidence_enabled(policy: dict[str, Any]) -> bool:
    return any(required for required, _ in _assertion_evidence_policies(policy).values())


def _positive_edge_assertion_subject(edge: dict[str, Any]) -> dict[str, Any]:
    """Bind the mathematics of an edge without its mutable lifecycle fields."""

    fields = (
        "id",
        "title",
        "inputs",
        "output",
        "acceptance",
        "semantic_profile",
        "taint",
        "assertion_evidence",
    )
    return {key: edge[key] for key in fields if key in edge}


def _validate_assertion_evidence(
    root: Path,
    *,
    label: str,
    subject: dict[str, Any],
    references: dict[str, dict[str, Any]],
    reference_contracts: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    allowed_modes: set[str] | None = None,
) -> set[str]:
    evidence = subject.get("assertion_evidence")
    if not isinstance(evidence, dict):
        raise ValidationError(f"{label} has no strict assertion_evidence")
    expected_subject_sha256 = assertion_subject_sha256(subject)
    actual_subject_sha256 = normalize_hash(
        str(evidence.get("subject_sha256", ""))
    )
    if actual_subject_sha256 != expected_subject_sha256:
        raise ValidationError(f"{label} assertion subject hash drifted")

    statement = evidence.get("statement")
    if not isinstance(statement, dict):
        raise ValidationError(f"{label} assertion evidence has no pinned statement")
    statement_path = _verify_file(
        root, statement, label=f"{label} assertion statement"
    )
    statement_text = read_statement_text(statement_path, label=f"{label} assertion statement")
    statement_pin = (
        str(statement.get("path", "")),
        normalize_hash(str(statement.get("sha256", ""))),
    )

    reference_ids = evidence.get("reference_ids", [])
    check_ids = evidence.get("check_ids", [])
    if (
        not isinstance(reference_ids, list)
        or reference_ids != sorted(set(reference_ids))
        or not all(isinstance(value, str) and value for value in reference_ids)
    ):
        raise ValidationError(
            f"{label} assertion evidence reference_ids must be sorted and unique"
        )
    if (
        not isinstance(check_ids, list)
        or check_ids != sorted(set(check_ids))
        or not all(isinstance(value, str) and value for value in check_ids)
    ):
        raise ValidationError(
            f"{label} assertion evidence check_ids must be sorted and unique"
        )
    unknown_references = [value for value in reference_ids if value not in references]
    if unknown_references:
        raise ValidationError(
            f"{label} assertion evidence has unknown references: "
            + ", ".join(unknown_references)
        )
    unknown_checks = [value for value in check_ids if value not in checks]
    if unknown_checks:
        raise ValidationError(
            f"{label} assertion evidence has unknown checks: "
            + ", ".join(unknown_checks)
        )

    mode = evidence.get("mode")
    permitted = allowed_modes or {"machine", "reference-gate"}
    if mode not in permitted:
        raise ValidationError(
            f"{label} assertion evidence mode {mode!r} is not allowed; expected one of "
            + ", ".join(sorted(permitted))
        )
    if mode == "declared-input":
        if reference_ids or check_ids:
            raise ValidationError(
                f"{label} declared-input evidence may not claim reference or machine proof"
            )
        root_role = subject.get("root_role")
        if root_role not in {"declared-problem", "explicit-hypothesis"}:
            raise ValidationError(
                f"{label} declared-input evidence requires root_role "
                "declared-problem or explicit-hypothesis"
            )
        declaration = evidence.get("declaration")
        if (
            not isinstance(declaration, dict)
            or set(declaration) != {"clause", "root_role"}
            or declaration.get("root_role") != root_role
            or not isinstance(declaration.get("clause"), str)
            or not declaration["clause"].strip()
        ):
            raise ValidationError(
                f"{label} declared-input evidence must bind the exact root_role and clause"
            )
        if declaration["clause"] not in statement_text:
            raise ValidationError(
                f"{label} declared-input clause is absent from the pinned statement"
            )
        return set()
    if mode == "machine":
        if subject.get("kind") == "root" and subject.get("root_role") != "proved-import":
            raise ValidationError(
                f"{label} machine evidence on a root requires root_role proved-import; "
                "declared problems and explicit hypotheses bind bytes without claiming truth"
            )
        if not check_ids:
            raise ValidationError(f"{label} machine assertion has no check_ids")
        binding_pin = evidence.get("machine_binding_manifest")
        if not isinstance(binding_pin, dict):
            raise ValidationError(
                f"{label} machine assertion has no machine_binding_manifest"
            )
        binding_path = _verify_file(
            root,
            binding_pin,
            label=f"{label} machine binding manifest",
        )
        binding = load_json(binding_path)
        if not isinstance(binding, dict) or binding.get("schema_version") != 1:
            raise ValidationError(
                f"{label} machine binding manifest schema_version must be 1"
            )
        if normalize_hash(str(binding.get("subject_sha256", ""))) != expected_subject_sha256:
            raise ValidationError(
                f"{label} machine binding manifest binds another subject"
            )
        if binding.get("statement") != statement:
            raise ValidationError(
                f"{label} machine binding manifest does not pin the exact statement"
            )
        if binding.get("check_ids") != check_ids:
            raise ValidationError(
                f"{label} machine binding manifest does not cover the exact checks"
            )
        if binding.get("reference_ids") != reference_ids:
            raise ValidationError(
                f"{label} machine binding manifest does not cover the exact Reference Gate inputs"
            )
        type_contract = binding.get("type_contract")
        if not isinstance(type_contract, dict):
            raise ValidationError(
                f"{label} machine binding manifest has no type_contract"
            )
        for field in ("object", "scope", "normalization", "quantifiers", "conclusion"):
            if not isinstance(type_contract.get(field), str) or not type_contract[field].strip():
                raise ValidationError(
                    f"{label} machine type_contract.{field} must be nonempty"
                )
        if type_contract["conclusion"] not in statement_text:
            raise ValidationError(
                f"{label} machine type conclusion is absent from the pinned statement"
            )
        binding_manifest_pin = (
            str(binding_pin.get("path", "")),
            normalize_hash(str(binding_pin.get("sha256", ""))),
        )
        reference_input_pins: set[tuple[str, str]] = set()
        if reference_ids:
            reference_proxy = {
                key: value for key, value in subject.items() if key != "assertion_evidence"
            }
            reference_proxy["assertion_evidence"] = {
                "mode": "reference-gate",
                "subject_sha256": expected_subject_sha256,
                "statement": statement,
                "reference_ids": reference_ids,
                "check_ids": [],
                "reference_contract_manifest": evidence.get(
                    "reference_contract_manifest"
                ),
            }
            _validate_assertion_evidence(
                root,
                label=f"{label} nested Reference Gate",
                subject=reference_proxy,
                references=references,
                reference_contracts=reference_contracts,
                checks=checks,
                allowed_modes={"reference-gate"},
            )
            manifest_pin = evidence["reference_contract_manifest"]
            reference_input_pins.add(
                (
                    str(manifest_pin.get("path", "")),
                    normalize_hash(str(manifest_pin.get("sha256", ""))),
                )
            )
            for reference_id in reference_ids:
                reference = references[reference_id]
                contract_pin = reference["contract"]
                reference_input_pins.add(
                    (
                        str(reference.get("path", "")),
                        normalize_hash(str(reference.get("sha256", ""))),
                    )
                )
                reference_input_pins.add(
                    (
                        str(contract_pin.get("path", "")),
                        normalize_hash(str(contract_pin.get("sha256", ""))),
                    )
                )
        elif evidence.get("reference_contract_manifest") is not None:
            raise ValidationError(
                f"{label} machine assertion has a Reference Gate manifest but no references"
            )
        for check_id in check_ids:
            semantic_pin = checks[check_id].get("semantic_interface_manifest")
            if semantic_pin is not None and semantic_pin != binding_pin:
                raise ValidationError(
                    f"{label} check {check_id} does not use the exact machine binding "
                    "manifest (which is also the semantic manifest)"
                )
            if (
                checks[check_id].get("kind") == "sat"
                and checks[check_id].get("sat_manifest") != binding_pin
            ):
                raise ValidationError(
                    f"{label} SAT check {check_id} does not use the exact "
                    "machine binding manifest"
                )
            check_inputs = {
                (
                    str(item.get("path", "")),
                    normalize_hash(str(item.get("sha256", ""))),
                )
                for item in checks[check_id].get("inputs", [])
                if isinstance(item, dict)
            }
            if statement_pin not in check_inputs:
                raise ValidationError(
                    f"{label} assertion statement is not pinned by check {check_id}"
                )
            if binding_manifest_pin not in check_inputs:
                raise ValidationError(
                    f"{label} machine binding manifest is not pinned by check {check_id}"
                )
            if not reference_input_pins.issubset(check_inputs):
                raise ValidationError(
                    f"{label} Reference Gate inputs are not all pinned by check {check_id}"
                )
        return set(check_ids)

    if mode == "reviewed-artifact":
        if reference_ids or check_ids:
            raise ValidationError(
                f"{label} reviewed-artifact evidence may not smuggle reference or check ids"
            )
        artifacts = evidence.get("artifacts")
        if not isinstance(artifacts, list) or not artifacts:
            raise ValidationError(
                f"{label} reviewed-artifact evidence has no pinned artifacts"
            )
        artifact_paths = [
            str(item.get("path", "")) for item in artifacts if isinstance(item, dict)
        ]
        if (
            len(artifact_paths) != len(artifacts)
            or artifact_paths != sorted(set(artifact_paths))
        ):
            raise ValidationError(
                f"{label} reviewed-artifact paths must be sorted and unique"
            )
        for number, artifact in enumerate(artifacts):
            _verify_file(
                root,
                artifact,
                label=f"{label} reviewed artifact {number}",
            )
        review = evidence.get("review")
        if not isinstance(review, dict):
            raise ValidationError(f"{label} reviewed-artifact evidence has no review")
        for field in ("reviewer", "reviewed_at", "scope"):
            if not isinstance(review.get(field), str) or not review[field].strip():
                raise ValidationError(
                    f"{label} reviewed-artifact review.{field} must be nonempty"
                )
        if review.get("verdict") != "supports-exact-assertion":
            raise ValidationError(
                f"{label} reviewed-artifact verdict must be supports-exact-assertion"
            )
        return set()

    if not reference_ids:
        raise ValidationError(f"{label} reference-gate assertion has no reference_ids")
    if check_ids:
        raise ValidationError(
            f"{label} reference-gate assertion may not smuggle machine check_ids"
        )
    manifest_pin = evidence.get("reference_contract_manifest")
    if not isinstance(manifest_pin, dict):
        raise ValidationError(
            f"{label} reference-gate assertion has no contract manifest"
        )
    manifest_path = _verify_file(
        root,
        manifest_pin,
        label=f"{label} assertion reference contract manifest",
    )
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValidationError(
            f"{label} assertion reference contract manifest schema_version must be 1"
        )
    if normalize_hash(str(manifest.get("subject_sha256", ""))) != expected_subject_sha256:
        raise ValidationError(
            f"{label} assertion reference contract manifest binds another subject"
        )
    mappings = manifest.get("references")
    if not isinstance(mappings, list):
        raise ValidationError(
            f"{label} assertion reference contract manifest references must be an array"
        )
    mapping_index: dict[str, dict[str, Any]] = {}
    for number, mapping in enumerate(mappings):
        if not isinstance(mapping, dict):
            raise ValidationError(
                f"{label} assertion reference mapping {number} is malformed"
            )
        reference_id = mapping.get("reference_id")
        if (
            not isinstance(reference_id, str)
            or not reference_id
            or reference_id in mapping_index
        ):
            raise ValidationError(
                f"{label} assertion reference mapping ids are malformed"
            )
        mapping_index[reference_id] = mapping
    if set(mapping_index) != set(reference_ids):
        raise ValidationError(
            f"{label} assertion contract manifest does not exactly cover references"
        )
    for reference_id, mapping in mapping_index.items():
        contract = reference_contracts.get(reference_id)
        if contract is None:
            raise ValidationError(
                f"{label} reference {reference_id} has no source-signature contract"
            )
        contract_pin = references[reference_id].get("contract", {})
        expected_contract_sha256 = normalize_hash(
            str(contract_pin.get("sha256", ""))
        )
        if normalize_hash(str(mapping.get("contract_sha256", ""))) != expected_contract_sha256:
            raise ValidationError(
                f"{label} reference {reference_id} contract hash drifted"
            )
        consumer_clause = mapping.get("consumer_clause")
        if consumer_clause != contract.get("conclusion"):
            raise ValidationError(
                f"{label} reference {reference_id} is not conclusion-exact"
            )
        if not isinstance(consumer_clause, str) or consumer_clause not in statement_text:
            raise ValidationError(
                f"{label} reference {reference_id} conclusion is absent from the pinned statement"
            )
        requirement_mappings = mapping.get("requirement_mappings")
        if not isinstance(requirement_mappings, list):
            raise ValidationError(
                f"{label} reference {reference_id} requirement_mappings must be an array"
            )
        by_requirement: dict[str, dict[str, Any]] = {}
        for number, requirement_mapping in enumerate(requirement_mappings):
            if not isinstance(requirement_mapping, dict):
                raise ValidationError(
                    f"{label} reference {reference_id} requirement mapping {number} is malformed"
                )
            requirement_id = requirement_mapping.get("requirement_id")
            if (
                not isinstance(requirement_id, str)
                or not requirement_id
                or requirement_id in by_requirement
            ):
                raise ValidationError(
                    f"{label} reference {reference_id} requirement mapping ids are malformed"
                )
            by_requirement[requirement_id] = requirement_mapping
        source_requirements = {
            item["id"]: item["statement"] for item in contract["requirements"]
        }
        if set(by_requirement) != set(source_requirements):
            raise ValidationError(
                f"{label} reference {reference_id} does not cover exact source requirements"
            )
        for requirement_id, requirement_mapping in by_requirement.items():
            if requirement_mapping.get("mode") != "exact":
                raise ValidationError(
                    f"{label} reference-only requirement {requirement_id} must be exact; "
                    "stronger or bridged requirements need machine evidence"
                )
            clause = requirement_mapping.get("consumer_clause")
            if clause != source_requirements[requirement_id]:
                raise ValidationError(
                    f"{label} reference {reference_id} requirement {requirement_id} is not exact"
                )
            if clause not in statement_text:
                raise ValidationError(
                    f"{label} reference {reference_id} requirement {requirement_id} "
                    "is absent from the pinned statement"
                )
    return set()


def _validate_strict_assertion_policy(
    root: Path,
    *,
    graph: dict[str, Any],
    references: dict[str, dict[str, Any]],
    reference_contracts: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    routes: dict[str, dict[str, Any]],
    policy: dict[str, Any],
    prospective_edge: str | None,
) -> tuple[int, set[str]]:
    policies = _assertion_evidence_policies(policy)
    root_required, root_modes = policies["root"]
    positive_required, positive_modes = policies["positive"]
    negative_required, negative_modes = policies["negative"]
    evidence_edges = [
        edge
        for edge in graph["edges"]
        if edge.get("status") in {"candidate", "earned"}
        or edge.get("id") == prospective_edge
    ]
    roots = set(graph["root_claim_ids"])
    earned_by_output: dict[str, list[dict[str, Any]]] = {}
    for edge in graph["edges"]:
        if edge.get("status") == "earned":
            earned_by_output.setdefault(edge["output"], []).append(edge)
    consumed_roots: set[str] = set()
    pending_claims = [
        claim_id for edge in evidence_edges for claim_id in edge.get("inputs", [])
    ]
    visited_claims: set[str] = set()
    while pending_claims:
        claim_id = pending_claims.pop()
        if claim_id in visited_claims:
            continue
        visited_claims.add(claim_id)
        if claim_id in roots:
            consumed_roots.add(claim_id)
            continue
        for producer in earned_by_output.get(claim_id, []):
            pending_claims.extend(producer.get("inputs", []))
    subjects: list[tuple[str, dict[str, Any], set[str]]] = []
    subjects.extend(
        (f"root claim {claim['id']}", claim, root_modes)
        for claim in graph["claims"]
        if claim["kind"] == "root"
        and (
            (root_required and claim["id"] in consumed_roots)
            or "assertion_evidence" in claim
        )
    )
    subjects.extend(
        (
            f"positive edge {edge['id']}",
            _positive_edge_assertion_subject(edge),
            positive_modes,
        )
        for edge in graph["edges"]
        if (
            edge.get("status") in {"candidate", "earned"}
            or edge.get("id") == prospective_edge
        )
        and (
            positive_required
            or "assertion_evidence" in edge
        )
    )
    # Retired/superseded routes record local administrative failure.  They do
    # not assert mathematical negation or global exhaustion.  If a route does
    # carry assertion evidence, validate it as an explicit reviewed record,
    # but never count it as the machine proof of an edge/claim no-go.
    subjects.extend(
        (f"retired route {route_id}", route, {"reviewed-artifact"})
        for route_id, route in routes.items()
        if route.get("status") in {"retired", "superseded"}
        and "assertion_evidence" in route
    )
    if negative_required:
        retired_without_exhaustion = [
            edge["id"]
            for edge in graph["edges"]
            if edge.get("status") == "retired"
            and not isinstance(edge.get("exhaustion"), dict)
        ]
        if retired_without_exhaustion:
            raise ValidationError(
                "negative assertion evidence forbids bare retired edges without exact "
                "all-route exhaustion subjects: "
                + ", ".join(retired_without_exhaustion)
            )
    subjects.extend(
        (f"retired edge {edge['id']} exhaustion", edge["exhaustion"], negative_modes)
        for edge in graph["edges"]
        if edge.get("status") == "retired"
        and isinstance(edge.get("exhaustion"), dict)
        and (
            negative_required
            or "assertion_evidence" in edge["exhaustion"]
        )
    )
    subjects.extend(
        (f"exhausted claim {claim['id']}", claim["exhaustion"], negative_modes)
        for claim in graph["claims"]
        if isinstance(claim.get("exhaustion"), dict)
        and (
            negative_required
            or "assertion_evidence" in claim["exhaustion"]
        )
    )

    check_ids: set[str] = set()
    for label, subject, allowed_modes in subjects:
        check_ids.update(
            _validate_assertion_evidence(
                root,
                label=label,
                subject=subject,
                references=references,
                reference_contracts=reference_contracts,
                checks=checks,
                allowed_modes=allowed_modes,
            )
        )
    return len(subjects), check_ids


def check_project(
    paths: ProjectPaths,
    *,
    run_checks: bool = False,
    prospective_edge: str | None = None,
    incremental_checks: bool = False,
    fresh_checks: bool = False,
    check_fresh_after_unix_ns: int | None = None,
    check_jobs: int | None = None,
) -> GateReport:
    if not run_checks and (
        incremental_checks
        or fresh_checks
        or check_fresh_after_unix_ns is not None
        or check_jobs is not None
    ):
        raise ValidationError("incremental/fresh check options require run_checks=True")
    if not incremental_checks and (
        fresh_checks or check_fresh_after_unix_ns is not None or check_jobs is not None
    ):
        raise ValidationError("fresh_checks/check_jobs require incremental_checks=True")
    if fresh_checks and check_fresh_after_unix_ns is not None:
        raise ValidationError(
            "fresh_checks and check_fresh_after_unix_ns are mutually exclusive"
        )
    if check_fresh_after_unix_ns is not None and (
        not isinstance(check_fresh_after_unix_ns, int)
        or isinstance(check_fresh_after_unix_ns, bool)
        or check_fresh_after_unix_ns < 0
    ):
        raise ValidationError("check_fresh_after_unix_ns must be nonnegative")
    graph = load_json(paths.graph)
    validate_graph(graph)
    edges = edge_index(graph)
    claims = claim_index(graph)
    if prospective_edge is not None and prospective_edge not in edges:
        raise ValidationError(f"unknown prospective edge: {prospective_edge}")
    policy = paths.config.get("policy", {})
    if not isinstance(policy, dict):
        raise ValidationError("config.policy must be an object")
    semantic_policy = _semantic_interface_policy(policy)
    kernel_policy = _kernel_composition_policy(policy)
    review_policy = independent_review_policy(policy)

    references_payload, references = _registry(paths.references, "references")
    checks_payload, checks = _registry(paths.checks, "checks")
    bindings_payload, bindings = _registry(paths.bindings, "bindings")
    strengths_payload, strengths = _registry(paths.strengths, "strengths")
    scopes_payload, scopes = _registry(paths.scopes, "scopes")
    resources_payload = load_json(paths.resources)
    if not isinstance(resources_payload, dict) or resources_payload.get("schema_version") != 1:
        raise ValidationError("resources.json schema_version must be 1")
    routes_payload, routes = _registry(paths.routes, "routes")
    definitions_payload = load_json(paths.definitions)
    definitions, definition_contracts, definition_notes = validate_definition_registry(
        paths.root,
        definitions_payload,
        graph=graph,
        routes=routes,
        references=references,
        checks=checks,
        policy=policy,
        prospective_edge=prospective_edge,
    )
    revoked_definition_ids = set(
        policy.get("definition_gate_policy", {}).get(
            "revoked_definition_ids", []
        )
    )
    claim_guard_check_ids = definition_claim_guard_check_ids(
        definitions,
        revoked_definition_ids=revoked_definition_ids,
    )

    research_base_payload: dict[str, Any] | None = None
    research_base_summary: ResearchBaseSummary | None = None
    research_base_policy = policy.get("research_base_policy", {"mode": "off"})
    if not isinstance(research_base_policy, dict):
        raise ValidationError("policy.research_base_policy must be an object")
    research_base_mode = research_base_policy.get("mode", "off")
    if research_base_mode not in {"off", "enforce"}:
        raise ValidationError("policy.research_base_policy.mode must be off or enforce")
    if research_base_mode == "enforce":
        if paths.research_base is None:
            raise ValidationError("research-base enforcement requires paths.research_base")
        loaded_research_base = load_json(paths.research_base)
        if not isinstance(loaded_research_base, dict):
            raise ValidationError("research-base must be a JSON object")
        research_base_payload = loaded_research_base
        allowed_research_reference_kinds = research_base_policy.get(
            "allowed_reference_kinds",
            ["literature-source-exact-admitted"],
        )
        if (
            not isinstance(allowed_research_reference_kinds, list)
            or not all(
                isinstance(value, str) and value
                for value in allowed_research_reference_kinds
            )
            or allowed_research_reference_kinds
            != sorted(set(allowed_research_reference_kinds))
        ):
            raise ValidationError(
                "policy.research_base_policy.allowed_reference_kinds must be a sorted unique string array"
            )
        research_base_summary = validate_research_base(
            research_base_payload,
            project_id=str(paths.config.get("project_id", "")),
            graph=graph,
            references=references,
            checks=checks,
            routes=routes,
            allowed_reference_kinds=set(allowed_research_reference_kinds),
        )

    _validate_attribution_policy(graph, references, policy)

    reference_contracts = _verify_references(paths.root, references, policy)
    for check_id, item in checks.items():
        _validate_check(paths.root, check_id, item, policy)
    _validate_reference_identity_checks(references, checks, policy)
    _validate_analytic_object_contracts(
        paths.root,
        graph=graph,
        references=references,
        reference_contracts=reference_contracts,
        checks=checks,
        policy=policy,
    )
    required_semantic_check_ids = _required_semantic_check_ids(
        graph,
        checks,
        semantic_policy,
        prospective_edge=prospective_edge,
    )
    missing_semantic_checks = sorted(
        check_id
        for check_id in required_semantic_check_ids
        if checks[check_id].get("semantic_interface_manifest") is None
    )
    if missing_semantic_checks and semantic_policy["mode"] == "enforce":
        raise ValidationError(
            "asserted machine checks have no sealed semantic interface: "
            + ", ".join(missing_semantic_checks)
        )
    _validate_bindings(
        paths.root,
        bindings,
        edges,
        references,
        reference_contracts,
        checks,
        reachable_claims(graph),
        require_source=bool(policy.get("require_binding_source", False)),
        require_reference_contracts=bool(
            policy.get("require_reference_contracts", False)
        ),
    )
    _validate_strengths(paths.root, strengths, edges, claims)
    _validate_scopes(paths.root, scopes, edges, claims, graph["target_claim_id"])
    _validate_routes(
        paths.root,
        routes,
        edges,
        list(policy.get("route_fingerprint_fields", ["object", "transform", "interface", "failure"])),
        require_lineage=policy.get("require_route_lineage", False),
    )
    analytic_integrity_manifests, analytic_integrity_check_ids = (
        _validate_analytic_route_integrity(
        paths.root,
        routes=routes,
        edges=edges,
        definitions=definitions,
        checks=checks,
        policy=policy,
        )
    )
    exhausted_edges, exhausted_claims = _validate_branch_exhaustion(
        paths.root,
        graph,
        routes,
        required=policy.get("require_branch_exhaustion", False),
    )
    _validate_resources(paths.root, resources_payload, edges, prospective_edge)
    strict_assertions, strict_assertion_check_ids = _validate_strict_assertion_policy(
        paths.root,
        graph=graph,
        references=references,
        reference_contracts=reference_contracts,
        checks=checks,
        routes=routes,
        policy=policy,
        prospective_edge=prospective_edge,
    )

    report = GateReport(
        graph=graph,
        registries={
            "references": references_payload,
            "checks": checks_payload,
            "bindings": bindings_payload,
            "strengths": strengths_payload,
            "scopes": scopes_payload,
            "resources": resources_payload,
            "routes": routes_payload,
            "definitions": definitions_payload,
            **(
                {"research_base": research_base_payload}
                if research_base_payload is not None
                else {}
            ),
        },
    )
    if analytic_integrity_manifests:
        report.notes.append(
            f"analytic integrity: {analytic_integrity_manifests} positive route manifests validated"
        )

    evidence_edges = [
        edge
        for edge in graph["edges"]
        if edge["status"] in {"candidate", "earned"} or edge["id"] == prospective_edge
    ]
    semantic_reference_issues: set[str] = set()
    independent_reviews: list[dict[str, Any]] = []
    pending_independent_review_edge_ids: list[str] = []
    to_run: set[str] = set(strict_assertion_check_ids) if run_checks else set()
    if run_checks:
        to_run.update(analytic_integrity_check_ids)
        to_run.update(claim_guard_check_ids)
    if run_checks and research_base_summary is not None:
        to_run.update(research_base_summary.machine_check_ids)
    for edge in evidence_edges:
        requirements = _requirements(edge, policy)
        ref_ids = _require_ids(edge, "references", references, requirements["references"])
        semantic_reference_issues.update(
            _positive_reference_semantic_issues(
                paths.root,
                ref_ids,
                references,
                reference_contracts,
                policy,
            )
        )
        check_ids = _require_ids(edge, "checks", checks, requirements["checks"])
        _validate_positive_check_kind_policy(
            edge_id=edge["id"],
            check_ids=check_ids,
            checks=checks,
            policy=policy,
        )
        binding_ids = _require_ids(edge, "bindings", bindings, requirements["bindings"])
        strength_ids = _require_ids(edge, "strengths", strengths, requirements["strengths"])
        scope_ids = _require_ids(edge, "scopes", scopes, requirements["scopes"])
        resource_ids = _edge_evidence(edge, "resources")
        route_ids = _require_ids(edge, "routes", routes, requirements["routes"])
        allowed_positive_reference_kinds = policy.get("positive_reference_kinds")
        if allowed_positive_reference_kinds is not None:
            if not isinstance(allowed_positive_reference_kinds, list) or not all(
                isinstance(value, str) and value
                for value in allowed_positive_reference_kinds
            ):
                raise ValidationError("policy.positive_reference_kinds is invalid")
            disallowed_refs = [
                ref_id
                for ref_id in ref_ids
                if references[ref_id].get("kind")
                not in set(allowed_positive_reference_kinds)
            ]
            if disallowed_refs:
                raise ValidationError(
                    f"edge {edge['id']} uses references not admitted for positive "
                    f"evidence: {', '.join(disallowed_refs)}"
                )
        inherited_taint = sorted(
            {
                taint
                for ref_id in ref_ids
                for taint in references[ref_id].get("declared_taint", [])
            }
        )
        if edge.get("taint", []) != inherited_taint:
            raise ValidationError(
                f"edge {edge['id']} reference taint mismatch: declared "
                f"{edge.get('taint', [])}, inherited {inherited_taint}"
            )
        if requirements["resources"] and not resource_ids:
            raise ValidationError(f"edge {edge['id']} has no resources evidence")
        consumption_ids = {
            item.get("id")
            for item in resources_payload.get("consumptions", [])
            if isinstance(item, dict) and item.get("edge_id") == edge["id"]
        }
        unknown_resources = [item_id for item_id in resource_ids if item_id not in consumption_ids]
        if unknown_resources:
            raise ValidationError(
                f"edge {edge['id']} has unknown resource consumptions: "
                + ", ".join(unknown_resources)
            )
        for binding_id in binding_ids:
            binding = bindings[binding_id]
            if binding["edge_id"] != edge["id"]:
                raise ValidationError(f"binding {binding_id} belongs to another edge")
            if not set(binding.get("reference_ids", [])).issubset(ref_ids):
                raise ValidationError(f"binding {binding_id} uses undeclared edge references")
            if not set(binding.get("check_ids", [])).issubset(check_ids):
                raise ValidationError(f"binding {binding_id} uses undeclared edge checks")
        bound_references = {
            ref_id
            for binding_id in binding_ids
            for ref_id in bindings[binding_id].get("reference_ids", [])
        }
        bound_checks = {
            check_id
            for binding_id in binding_ids
            for check_id in bindings[binding_id].get("check_ids", [])
        }
        if bound_references != set(ref_ids):
            raise ValidationError(
                f"edge {edge['id']} reference evidence is not exactly covered by bindings"
            )
        if bound_checks != set(check_ids):
            raise ValidationError(
                f"edge {edge['id']} check evidence is not exactly covered by bindings"
            )
        for category_ids, registry, label in (
            (strength_ids, strengths, "strength"),
            (scope_ids, scopes, "scope"),
            (route_ids, routes, "route"),
        ):
            for item_id in category_ids:
                if registry[item_id]["edge_id"] != edge["id"]:
                    raise ValidationError(f"{label} {item_id} belongs to another edge")
        expected_route_status = "candidate" if edge["status"] == "candidate" else "earned"
        for route_id in route_ids:
            if routes[route_id]["status"] != expected_route_status:
                raise ValidationError(
                    f"route {route_id} is {routes[route_id]['status']}, expected "
                    f"{expected_route_status} for edge {edge['id']}"
                )
        if run_checks and (prospective_edge is None or edge["id"] == prospective_edge):
            to_run.update(check_ids)
        if review_policy["enabled"]:
            if (
                edge.get("status") == "earned"
                or edge.get("id") == prospective_edge
                or "independent_review" in edge
            ):
                independent_reviews.append(
                    validate_independent_edge_review(paths.root, edge)
                )
            else:
                pending_independent_review_edge_ids.append(edge["id"])
        if kernel_policy["mode"] == "enforce" or "kernel_chain" in edge:
            chain = edge.get("kernel_chain")
            if not isinstance(chain, dict):
                raise ValidationError(
                    f"edge {edge['id']} has no exact kernel_chain"
                )
            entity_id = chain.get("entity_id")
            if not isinstance(entity_id, str) or not entity_id:
                raise ValidationError(
                    f"edge {edge['id']} kernel_chain has no entity_id"
                )
            expected_chain = kernel_composition_contract_for_edge(
                paths,
                graph=graph,
                edge=edge,
                checks=checks,
                entity_id=entity_id,
            )
            if chain != expected_chain:
                raise ValidationError(
                    f"edge {edge['id']} kernel_chain drifted from the current "
                    "frozen Lean plan, exact producer inputs, or kernel receipts"
                )
            report.kernel_composition_by_edge[edge["id"]] = expected_chain

    kernel_backed_check_ids = {
        contract["formalization_check_id"]
        for contract in report.kernel_composition_by_edge.values()
    }
    to_run.difference_update(kernel_backed_check_ids)
    validated_transition_receipt_ids = _validate_earned_transition_receipts(
        paths,
        graph=graph,
        checks=checks,
        kernel_composition_by_edge=report.kernel_composition_by_edge,
        required=kernel_policy["mode"] == "enforce",
    )
    report.policy_reduced_reasons = _policy_reduced_reasons(
        policy,
        semantic_policy=semantic_policy,
        kernel_policy=kernel_policy,
    )
    target_claim_id = graph["target_claim_id"]
    target_closed = target_claim_id in reachable_claims(graph)
    target_assembly_edge_ids = sorted(
        edge["id"]
        for edge in graph["edges"]
        if edge.get("status") == "earned"
        and edge.get("output") == target_claim_id
        and edge["id"] in validated_transition_receipt_ids
        and report.kernel_composition_by_edge.get(edge["id"], {}).get(
            "assembly_root"
        )
    )
    if target_closed and target_assembly_edge_ids:
        aggregate_review = (
            {
                "reviewer_id": "independent-edge-review-closure",
                "contract_sha256": sha256_json(
                    {
                        edge_id: edge_review_contract_sha256(edges[edge_id])
                        for edge_id in sorted(validated_transition_receipt_ids)
                    }
                ),
            }
            if review_policy["enabled"]
            else None
        )
        report.assurance = machine_assurance(
            review_policy,
            review=aggregate_review,
            policy_reduced_reasons=report.policy_reduced_reasons,
        )
    elif target_closed:
        report.assurance = {
            "machine_verification": "pending",
            "independent_review": (
                "declared-recorded"
                if review_policy["enabled"]
                else "opted-out"
            ),
            "label": "closed-graph-pending-kernel-assembly",
            "policy_reduced_reasons": report.policy_reduced_reasons,
        }
    else:
        report.assurance = {
            "machine_verification": "pending",
            "independent_review": (
                "pending" if review_policy["enabled"] else "opted-out"
            ),
            "label": "open",
            "policy_reduced_reasons": report.policy_reduced_reasons,
        }

    if incremental_checks:
        # Imported lazily because the incremental runner consumes the public
        # registered-check functions from this module.
        from .incremental_checks import run_registered_checks_incremental

        batch = run_registered_checks_incremental(
            paths,
            to_run,
            fresh=fresh_checks,
            fresh_after_unix_ns=check_fresh_after_unix_ns,
            jobs=check_jobs,
        )
        if batch.failures:
            raise ValidationError(
                "incremental registered checks failed:\n- "
                + "\n- ".join(
                    f"{row['check_id']}: {row['reason']}" for row in batch.failures
                )
            )
        for result in batch.results:
            report.checks_run.append(result.receipt)
            report.check_dispositions[result.check_id] = result.disposition
    else:
        for check_id in sorted(to_run):
            report.checks_run.append(
                _run_check(paths.root, check_id, checks[check_id], paths=paths)
            )
            report.check_dispositions[check_id] = "executed-fresh"

    reachable = reachable_claims(graph)
    report.notes.append(
        f"graph valid: {len(graph['claims'])} claims, {len(graph['edges'])} edges, "
        f"{len(reachable)} reachable claims"
    )
    report.notes.append(f"reference registry passed: {len(references)} pinned references")
    report.notes.append(
        f"check registry passed: {len(checks)} registered checks; "
        + (
            ", ".join(
                f"{disposition}={count}"
                for disposition, count in sorted(
                    Counter(report.check_dispositions.values()).items()
                )
            )
            if report.check_dispositions
            else "0 executed"
        )
    )
    report.notes.append(f"binding gate passed: {len(bindings)} exact bindings")
    report.notes.append(f"strength gate passed: {len(strengths)} implications")
    report.notes.append(f"scope gate passed: {len(scopes)} reviews")
    report.notes.append(f"route gate passed: {len(routes)} fingerprints")
    report.notes.extend(definition_notes)
    if research_base_summary is not None:
        report.notes.append(
            "research-base gate passed: "
            f"primary={research_base_summary.primary_edge_id}, "
            f"foundations={research_base_summary.foundations}, "
            f"edges={research_base_summary.edge_classes}, "
            f"route-classes={research_base_summary.route_classes}, "
            f"rewires={research_base_summary.rewires}"
        )
    report.notes.append(
        "branch-death gate passed: "
        f"{exhausted_edges} exhausted edges, {exhausted_claims} exhausted claims"
    )
    report.notes.append(
        f"resource gate passed: {len(resources_payload.get('resources', []))} resources"
    )
    report.notes.append(
        f"strict assertion gate passed: {strict_assertions} asserted subjects"
    )
    if review_policy["enabled"]:
        report.notes.append(
            "independent review gate passed: "
            f"{len(independent_reviews)} current candidate/earned contracts"
        )
        if pending_independent_review_edge_ids:
            report.notes.append(
                "independent review pending for open candidates: "
                + ", ".join(sorted(pending_independent_review_edge_ids))
            )
    else:
        report.notes.append(
            "independent review opt-out: machine-verified-unreviewed; reason="
            + str(review_policy["reason"])
        )
    if kernel_policy["mode"] == "enforce":
        report.notes.append(
            "kernel composition gate passed: "
            f"{len(report.kernel_composition_by_edge)} exact graph-to-Lean contracts"
        )
        report.notes.append(
            "earned transition receipts passed: "
            f"{len(validated_transition_receipt_ids)} exact receipts"
        )
    else:
        report.notes.append(
            "kernel composition policy reduced: "
            f"mode={kernel_policy['mode']}; reason="
            + str(kernel_policy.get("reason") or "legacy policy block absent")
        )
    if semantic_policy["mode"] == "off":
        report.notes.append("semantic interface gate: off")
    elif semantic_policy["mode"] == "audit":
        report.notes.append(
            "semantic interface audit only: "
            f"{len(missing_semantic_checks)} required checks are unsealed; "
            f"{len(semantic_reference_issues)} positive Reference Gate issues; "
            "old machine receipts are not semantic acceptance"
        )
        if missing_semantic_checks:
            report.notes.append(
                "unsealed semantic checks: " + ", ".join(missing_semantic_checks)
            )
        for issue in sorted(semantic_reference_issues):
            report.notes.append("semantic reference audit: " + issue)
    else:
        sealed_count = sum(
            checks[check_id].get("semantic_interface_manifest") is not None
            for check_id in required_semantic_check_ids
        )
        report.notes.append(
            f"semantic interface gate passed: {sealed_count} sealed machine checks"
        )
    return report
