from __future__ import annotations

from datetime import datetime
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import (
    load_json,
    require_binding_artifact,
    resolve_inside,
    sha256_file,
    sha256_json,
)


INDEPENDENT_REVIEW_VERDICT = "accepts-current-contract"
MACHINE_REVIEWED_ASSURANCE = (
    "machine-verified-declared-independent-review-recorded"
)
MACHINE_UNREVIEWED_ASSURANCE = "machine-verified-unreviewed"
MACHINE_PENDING_REVIEWED_ASSURANCE = (
    "declared-independent-review-recorded-pending-machine"
)
MACHINE_PENDING_UNREVIEWED_ASSURANCE = "unreviewed-pending-machine"
MACHINE_REDUCED_ASSURANCE = "machine-checked-edge-graph"
MACHINE_REDUCED_PENDING_ASSURANCE = "policy-reduced-pending-machine"

_EDGE_REVIEW_EXCLUDED_FIELDS = {
    "assertion_evidence",
    "candidate_at",
    "earned_at",
    "independent_review",
    "owner",
    "refresh_history",
    "status",
    "transition_receipt",
    "transition_receipt_sha256",
}


def independent_review_policy(policy: dict[str, Any]) -> dict[str, Any]:
    """Normalize the default-on independent-review policy."""

    raw = policy.get("independent_review_policy")
    if raw is None:
        return {"enabled": True, "reason": None, "explicit": False}
    if not isinstance(raw, dict):
        raise ValidationError("policy.independent_review_policy must be an object")
    unknown = sorted(set(raw) - {"enabled", "reason"})
    if unknown:
        raise ValidationError(
            "policy.independent_review_policy has unknown fields: "
            + ", ".join(unknown)
        )
    enabled = raw.get("enabled")
    if not isinstance(enabled, bool):
        raise ValidationError(
            "policy.independent_review_policy.enabled must be boolean"
        )
    reason = raw.get("reason")
    if enabled:
        if reason is not None and (
            not isinstance(reason, str) or not reason.strip()
        ):
            raise ValidationError(
                "policy.independent_review_policy.reason must be nonblank when present"
            )
        normalized_reason = reason.strip() if isinstance(reason, str) else None
    else:
        if not isinstance(reason, str) or not reason.strip():
            raise ValidationError(
                "disabling independent review requires "
                "policy.independent_review_policy.reason"
            )
        normalized_reason = reason.strip()
    return {
        "enabled": enabled,
        "reason": normalized_reason,
        "explicit": True,
    }


def edge_review_contract_sha256(edge: dict[str, Any]) -> str:
    """Hash the complete candidate contract without lifecycle/review metadata."""

    return sha256_json(
        {
            key: value
            for key, value in edge.items()
            if key not in _EDGE_REVIEW_EXCLUDED_FIELDS
        }
    )


def validate_independent_edge_review(
    root: Path,
    edge: dict[str, Any],
) -> dict[str, Any]:
    review = edge.get("independent_review")
    if not isinstance(review, dict):
        raise ValidationError(
            f"edge {edge.get('id')} has no independent review for its current contract"
        )
    expected_fields = {
        "artifact",
        "contract_sha256",
        "implementer_id",
        "reviewed_at_utc",
        "reviewer_id",
        "schema_version",
        "verdict",
    }
    if set(review) != expected_fields:
        raise ValidationError(
            f"edge {edge.get('id')} independent review fields must exactly be: "
            + ", ".join(sorted(expected_fields))
        )
    if review.get("schema_version") != 1:
        raise ValidationError(
            f"edge {edge.get('id')} independent review schema_version must be 1"
        )
    implementer_id = review.get("implementer_id")
    reviewer_id = review.get("reviewer_id")
    if not isinstance(implementer_id, str) or len(implementer_id.strip()) < 5:
        raise ValidationError(
            f"edge {edge.get('id')} independent review has no stable implementer id"
        )
    if not isinstance(reviewer_id, str) or len(reviewer_id.strip()) < 5:
        raise ValidationError(
            f"edge {edge.get('id')} independent review has no stable reviewer id"
        )
    implementer_id = implementer_id.strip()
    reviewer_id = reviewer_id.strip()
    if reviewer_id == implementer_id:
        raise ValidationError(
            f"edge {edge.get('id')} reviewer is not independent of its implementer"
        )
    if edge.get("candidate_implementer_id") != implementer_id:
        raise ValidationError(
            f"edge {edge.get('id')} independent review implementer identity drifted"
        )
    if review.get("verdict") != INDEPENDENT_REVIEW_VERDICT:
        raise ValidationError(
            f"edge {edge.get('id')} independent review verdict must be "
            f"{INDEPENDENT_REVIEW_VERDICT}"
        )
    reviewed_at = review.get("reviewed_at_utc")
    if not isinstance(reviewed_at, str) or not reviewed_at.strip():
        raise ValidationError(
            f"edge {edge.get('id')} independent review timestamp is missing"
        )
    try:
        timestamp = datetime.fromisoformat(reviewed_at.replace("Z", "+00:00"))
    except ValueError as exc:
        raise ValidationError(
            f"edge {edge.get('id')} independent review timestamp must be ISO-8601"
        ) from exc
    if timestamp.tzinfo is None:
        raise ValidationError(
            f"edge {edge.get('id')} independent review timestamp needs a UTC offset"
        )
    expected_contract = edge_review_contract_sha256(edge)
    if review.get("contract_sha256") != expected_contract:
        raise ValidationError(
            f"edge {edge.get('id')} independent review contract hash drifted"
        )
    artifact = review.get("artifact")
    if not isinstance(artifact, dict) or set(artifact) != {"path", "sha256"}:
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact pin is malformed"
        )
    artifact_path = resolve_inside(
        root,
        str(artifact.get("path", "")),
        must_exist=True,
    )
    require_binding_artifact(
        artifact_path,
        role="review",
        label=f"edge {edge.get('id')} independent review artifact",
    )
    if sha256_file(artifact_path) != str(artifact.get("sha256", "")).lower():
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact hash drifted"
        )
    artifact_payload = load_json(artifact_path)
    expected_artifact = {
        "schema_version": 1,
        "edge_id": edge.get("id"),
        "contract_sha256": expected_contract,
        "implementer_id": implementer_id,
        "reviewer_id": reviewer_id,
        "reviewed_at_utc": reviewed_at,
        "verdict": INDEPENDENT_REVIEW_VERDICT,
    }
    if not isinstance(artifact_payload, dict):
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact must be a JSON object"
        )
    unknown_artifact_fields = sorted(
        set(artifact_payload) - {*expected_artifact, "findings"}
    )
    if unknown_artifact_fields:
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact has unknown fields: "
            + ", ".join(unknown_artifact_fields)
        )
    if any(
        artifact_payload.get(field) != expected
        for field, expected in expected_artifact.items()
    ):
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact does not bind the "
            "exact edge, identities, timestamp, verdict, and contract hash"
        )
    findings = artifact_payload.get("findings")
    if (
        not isinstance(findings, list)
        or not findings
        or not all(isinstance(item, str) and item.strip() for item in findings)
    ):
        raise ValidationError(
            f"edge {edge.get('id')} independent review artifact must record "
            "at least one concrete finding"
        )
    return {
        "reviewer_id": reviewer_id,
        "implementer_id": implementer_id,
        "reviewed_at_utc": reviewed_at,
        "contract_sha256": expected_contract,
        "artifact": artifact,
        "verdict": INDEPENDENT_REVIEW_VERDICT,
    }


def machine_assurance(
    review_policy: dict[str, Any],
    *,
    review: dict[str, Any] | None = None,
    machine_verification: str = "verified",
    policy_reduced_reasons: list[str] | None = None,
) -> dict[str, Any]:
    if machine_verification not in {"pending", "verified"}:
        raise ValidationError(
            "machine_verification must be pending or verified"
        )
    reduced = sorted(set(policy_reduced_reasons or []))
    if reduced:
        return {
            "machine_verification": machine_verification,
            "independent_review": (
                "declared-recorded"
                if review_policy["enabled"] and review is not None
                else "opted-out" if not review_policy["enabled"]
                else "pending"
            ),
            "label": (
                MACHINE_REDUCED_ASSURANCE
                if machine_verification == "verified"
                else MACHINE_REDUCED_PENDING_ASSURANCE
            ),
            "policy_reduced_reasons": reduced,
            **(
                {"opt_out_reason": review_policy["reason"]}
                if not review_policy["enabled"]
                else {}
            ),
        }
    if review_policy["enabled"]:
        if not isinstance(review, dict):
            raise ValidationError(
                "declared independent review assurance requires current review "
                "evidence"
            )
        return {
            "machine_verification": machine_verification,
            "independent_review": "declared-recorded",
            "label": (
                MACHINE_REVIEWED_ASSURANCE
                if machine_verification == "verified"
                else MACHINE_PENDING_REVIEWED_ASSURANCE
            ),
            "reviewer_id": review["reviewer_id"],
            "review_identity_assurance": "declared-local-id-only",
            "contract_sha256": review["contract_sha256"],
        }
    return {
        "machine_verification": machine_verification,
        "independent_review": "opted-out",
        "label": (
            MACHINE_UNREVIEWED_ASSURANCE
            if machine_verification == "verified"
            else MACHINE_PENDING_UNREVIEWED_ASSURANCE
        ),
        "opt_out_reason": review_policy["reason"],
    }
