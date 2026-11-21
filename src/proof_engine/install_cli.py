from __future__ import annotations

import argparse
import sys
from pathlib import Path

from .errors import ProofEngineError
from .installer import DEFAULT_ORIGIN, install_project
from .migration import build_legacy_v3_initial_data


def add_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--target", type=Path, required=True)
    parser.add_argument("--project-id")
    parser.add_argument("--root-claim", default="CLAIM-ROOT")
    parser.add_argument("--target-claim", default="CLAIM-TARGET")
    parser.add_argument("--origin", default=DEFAULT_ORIGIN)
    parser.add_argument("--update", action="store_true")
    parser.add_argument(
        "--adopt-managed-runtime",
        action="store_true",
        help=(
            "with --update, replace locally drifted managed runtime files and "
            "write a hash-pinned adoption receipt; project config/data are untouched"
        ),
    )
    parser.add_argument("--legacy-graph", type=Path)
    parser.add_argument("--normalization", default="project-canonical")
    parser.add_argument(
        "--allowed-check-kind",
        action="append",
        choices=["formalization", "certificate", "sat", "script"],
    )
    parser.add_argument("--forbidden-input-prefix", action="append")
    parser.add_argument(
        "--semantic-interface-mode",
        choices=["off", "audit", "enforce"],
        default="enforce",
        help="new projects default to enforce; legacy graph imports always start in audit",
    )
    parser.add_argument("--dry-run", action="store_true")


def run_install(args: argparse.Namespace) -> int:
    try:
        if args.update and args.legacy_graph:
            raise ProofEngineError("--update and --legacy-graph cannot be combined")
        if args.adopt_managed_runtime and not args.update:
            raise ProofEngineError("--adopt-managed-runtime requires --update")
        initial_data = None
        receipt = None
        project_id = args.project_id or args.target.resolve().name
        if args.legacy_graph:
            initial_data, receipt = build_legacy_v3_initial_data(
                args.target,
                args.legacy_graph,
                project_id=project_id,
                target_claim_id=args.target_claim,
                normalization=args.normalization,
                origin=args.origin,
                allowed_check_kinds=args.allowed_check_kind,
                forbidden_input_prefixes=args.forbidden_input_prefix,
            )
        if args.dry_run:
            if receipt is None:
                raise ProofEngineError("--dry-run currently requires --legacy-graph")
            print(
                "proof-engine migration dry-run: PASS: "
                f"{receipt['claim_count']} claims, {receipt['edge_count']} edges, "
                f"{receipt['route_fingerprint_count']} route fingerprints, 0 earned"
            )
            return 0
        record = install_project(
            args.target,
            project_id=project_id,
            root_claim=args.root_claim,
            target_claim=args.target_claim,
            origin=args.origin,
            update_only=args.update,
            allowed_check_kinds=args.allowed_check_kind,
            forbidden_input_prefixes=args.forbidden_input_prefix,
            semantic_interface_mode=args.semantic_interface_mode,
            initial_data=initial_data,
            adopt_managed_runtime=args.adopt_managed_runtime,
        )
    except ProofEngineError as exc:
        print(f"proof-engine install: FAIL: {exc}", file=sys.stderr)
        return 2
    print(
        f"proof-engine install: PASS: {record['version']} -> {args.target.resolve()}"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Import or update Proof Engine Infrastructure")
    add_arguments(parser)
    return run_install(parser.parse_args(argv))


if __name__ == "__main__":
    raise SystemExit(main())
