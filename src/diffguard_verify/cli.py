"""Minimal stdlib CLI for diffguard-verify."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from diffguard_verify.evm_diff_watcher import Web3DiffWatcher
from diffguard_verify.fuzz_triage import PatchRewardsFuzzer, SourceLanguage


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
        description="Deterministic Solidity upgrade diff analyzer and fuzz-target ranker.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_diff = sub.add_parser("diff-sol", help="Analyze two Solidity files for upgrade risks.")
    p_diff.add_argument("old_file", type=Path)
    p_diff.add_argument("new_file", type=Path)
    p_diff.add_argument("--protocol", default="Contract")

    p_fuzz = sub.add_parser("rank-fuzz", help="Rank C/C++/Rust parser targets in a file.")
    p_fuzz.add_argument("source_file", type=Path)
    p_fuzz.add_argument("--top", type=int, default=10)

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

    return 1


if __name__ == "__main__":
    sys.exit(main())
