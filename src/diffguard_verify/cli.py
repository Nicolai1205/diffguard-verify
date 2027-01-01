"""Minimal stdlib CLI for diffguard-verify."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from diffguard_verify.evm_diff_watcher import Web3DiffWatcher
from diffguard_verify.fuzz_triage import PatchRewardsFuzzer, SourceLanguage
from diffguard_verify.spec_skeptic import (
    audit_lean_repo,
    audit_proof_file,
    write_atlas_outputs,
)


def _detect_lang(path: Path) -> SourceLanguage:
    ext = path.suffix.lower()
    if ext == ".rs":
        return SourceLanguage.RUST
    if ext in (".cc", ".cpp", ".cxx", ".hpp"):
        return SourceLanguage.CPP
    return SourceLanguage.C


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="diffguard-verify",
        description=(
            "Deterministic Solidity upgrade diff analyzer, fuzz-target ranker, "
            "and Lean 4.34 Spec-TCB & soundness loophole auditor."
        ),
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_diff = sub.add_parser("diff-sol", help="Analyze two Solidity files for upgrade risks.")
    p_diff.add_argument("old_file", type=Path)
    p_diff.add_argument("new_file", type=Path)
    p_diff.add_argument("--protocol", default="Contract")

    p_fuzz = sub.add_parser("rank-fuzz", help="Rank C/C++/Rust parser targets in a file.")
    p_fuzz.add_argument("source_file", type=Path)
    p_fuzz.add_argument("--top", type=int, default=10)

    p_spec = sub.add_parser(
        "spec-skeptic",
        help="Run read-only Lean 4.34 Spec-TCB Atlas & optional solution soundness audit.",
    )
    p_spec.add_argument(
        "repo_lean_dir",
        type=Path,
        nargs="?",
        default=None,
        help=(
            "Path to the Lean project root containing ComparatorChallenges/ "
            "(read-only; optional when --proof-file is set)."
        ),
    )
    p_spec.add_argument(
        "--out-json", type=Path, default=None, help="Output path for JSON atlas."
    )
    p_spec.add_argument(
        "--out-md", type=Path, default=None, help="Output path for Markdown report."
    )
    p_spec.add_argument(
        "--scan-solutions",
        action="store_true",
        help="Also run Proof-Soundness loophole scan over solution_module transitive closures.",
    )
    p_spec.add_argument(
        "--proof-file",
        type=Path,
        default=None,
        help="Run Proof-Soundness loophole scan on a single .lean file instead of full repo.",
    )
    p_spec.add_argument(
        "--top",
        type=int,
        default=30,
        help="Number of top Spec-TCB challenges to include in Markdown report table.",
    )

    args = parser.parse_args(argv)
    if args.cmd == "diff-sol":
        old_src = args.old_file.read_text(encoding="utf-8")
        new_src = args.new_file.read_text(encoding="utf-8")
        report = Web3DiffWatcher().analyze_upgrade_sources(
            target_name=args.protocol, before_source=old_src, after_source=new_src
        )
        payload = {
            "target_name": report.target_name,
            "max_severity": str(report.max_severity),
            "finding_count": len(report.findings),
            "findings": [
                {
                    "finding_class": str(f.finding_class),
                    "severity": str(f.severity),
                    "title": f.title,
                    "evidence": f.evidence,
                }
                for f in report.findings
            ],
        }
        print(json.dumps(payload, indent=2))
        return 0

    if args.cmd == "rank-fuzz":
        if args.top < 1:
            parser.error("--top must be >= 1")
        src = args.source_file.read_text(encoding="utf-8")
        ranked = PatchRewardsFuzzer().rank_targets(
            source_code=src,
            file_path=str(args.source_file),
            language=_detect_lang(args.source_file),
        )[: args.top]
        print(
            json.dumps(
                [
                    {
                        "file": c.file_path,
                        "function": c.function_name,
                        "language": str(c.language),
                        "score": c.priority_score,
                        "signals": [str(s) for s in c.signals],
                    }
                    for c in ranked
                ],
                indent=2,
            )
        )
        return 0

    if args.cmd == "spec-skeptic":
        if args.proof_file is not None:
            findings = audit_proof_file(args.proof_file)
            payload = {
                "proof_file": str(args.proof_file),
                "finding_count": len(findings),
                "findings": [f.to_dict() for f in findings],
            }
            print(json.dumps(payload, indent=2))
            return 0 if not findings else 2

        if args.repo_lean_dir is None:
            parser.error("spec-skeptic requires repo_lean_dir unless --proof-file is given")
        if args.top < 1:
            parser.error("--top must be >= 1")

        atlas = audit_lean_repo(args.repo_lean_dir, scan_solutions=args.scan_solutions)
        written_json, written_md = write_atlas_outputs(
            atlas,
            out_json=args.out_json,
            out_md=args.out_md,
            top_n=args.top,
        )
        stdout_payload = {
            "schema_version": atlas.schema_version,
            "upstream_commit_sha": atlas.attribution.upstream_commit_sha,
            "lean_toolchain": atlas.attribution.lean_toolchain,
            "out_json": str(written_json) if written_json is not None else None,
            "out_md": str(written_md) if written_md is not None else None,
            "summary": atlas.summary,
        }
        print(json.dumps(stdout_payload, indent=2))
        return 0

    return 1


if __name__ == "__main__":
    sys.exit(main())
