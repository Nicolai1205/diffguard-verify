"""Spec-Skeptic: Lean 4.34 State-Machine TCB Atlas & Proof-Soundness Loophole Auditor.

Strictly read-only static auditor for Lean 4.34 formalization benchmarks (such as
OpenAI's 505-challenge ComparatorChallenges corpus). Never executes Lean, Lake, or
any code inside the audited repository.

Architecture:
1. True Lean 4.34 character state-machine lexer (`lex_lean4`):
   - Tracks arbitrarily nested block comments (`/- ... /- ... -/ ... -/`),
     including docstrings (`/-- ... -/`) and module docs (`/-! ... -/`).
   - Strips `--` line comments without losing line numbers.
   - Masks string literals (`"..."` with `\\`/`\"` escapes and `r#"..."#` raw strings)
     and char literals (`'a'`, `'\\''`, `'\\n'`) without corrupting Lean prime
     identifiers (`f'`, `h''`).
   - Preserves guillemet-quoted identifiers (`«...»`) as `is_quoted=True` so
     quoted keywords like `«def»` never trigger false declaration hits.
2. Token-stream Lean 4.34 parser (`parse_lean4_source`):
   - Handles Lean 4.34 `module`, `public import`, `private import`, `meta import`,
     `import all`, `@[expose]`, `attribute [...] in`, `set_option ... in`,
     `mutual ... end`, `where`, and all TCB declarations (`structure`, `class`,
     `inductive`, `coinductive`, `abbrev`, `def`, `opaque`, `partial`, `unsafe`,
     `axiom`, `local instance`, `scoped instance`, `notation`, `macro`, `syntax`,
     `elab`).
3. Full 505-challenge discovery & transitive non-Mathlib import closure:
   - Discovers every `*.json` under `ComparatorChallenges/` via `rglob("*.json")`.
   - Handles tri-state `enable_nanoda`: `"true" | "false" | "omitted"`.
   - Resolves `lakefile.lean` `srcDir` mappings (including `HodgeConjecture.*` ->
     `ComparatorChallenges/HodgeConjectureCMAbelianVarieties/HodgeConjecture/*`)
     and `OAI.*` / `ComparatorChallenges.*` imports across the full transitive closure.
4. Strict separation of Spec-TCB Scan vs Proof-Soundness Scan:
   - Spec-TCB Scan measures spec attack surface (transitive files, code LOC, bespoke
     declarations, non-Mathlib imports, `opaque`/`partial`/`unsafe`/`axiom`/instance
     mutations/`macro`/`syntax`/`notation`/`set_option`) while ignoring expected
     stub `:= by sorry` on declared challenge target theorems.
   - Proof-Soundness Scan (`scan_proof_soundness` / `--scan-solutions`) flags ANY
     real-code occurrence of `sorry`, `admit`, `sorryAx`, `axiom`, `native_decide`,
     `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by]`, `@[extern]`,
     and `unsafe`.
"""

from __future__ import annotations

import json
import re
import statistics
import unicodedata
from collections import Counter, deque
from dataclasses import dataclass, field
from enum import StrEnum
from pathlib import Path
from typing import Any

from diffguard_verify.validators import (
    ValidationError,
    validate_non_empty_str,
    validate_positive_int,
)

SCHEMA_VERSION = "1.0.0"

STD_AND_MATHLIB_ROOTS: frozenset[str] = frozenset(
    {
        "Mathlib",
        "Std",
        "Init",
        "Lean",
        "Batteries",
        "Qq",
        "Aesop",
        "ProofWidgets",
        "ImportGraph",
        "Plausible",
        "Lake",
    }
)

_DECL_MODIFIERS: frozenset[str] = frozenset(
    {
        "private",
        "protected",
        "public",
        "noncomputable",
        "partial",
        "unsafe",
        "local",
        "scoped",
        "meta",
        "nonrec",
    }
)

_BESPOKE_DECL_KEYWORDS: frozenset[str] = frozenset(
    {
        "structure",
        "class",
        "inductive",
        "coinductive",
        "abbrev",
        "def",
        "opaque",
        "axiom",
        "theorem",
        "lemma",
        "instance",
        "notation",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "elab_rules",
        "declare_syntax_cat",
    }
)

_SYNTAX_DECL_KEYWORDS: frozenset[str] = frozenset(
    {
        "notation",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "elab_rules",
        "declare_syntax_cat",
    }
)

_SOUNDNESS_EXACT_TOKENS: dict[str, tuple[str, str]] = {
    "sorry": ("PROOF_SORRY", "Incomplete proof stub `sorry`"),
    "admit": ("PROOF_ADMIT", "Incomplete proof tactic `admit`"),
    "sorryAx": ("PROOF_SORRY_AX", "Direct reference to unsound axiom `sorryAx`"),
    "native_decide": ("NATIVE_DECIDE", "Kernel-bypassing `native_decide` compiler evaluation"),
    "unsafe": ("UNSAFE_CODE", "`unsafe` construct bypassing Lean kernel soundness"),
}

_SOUNDNESS_DOTTED_SUFFIXES: dict[str, tuple[str, str]] = {
    "Lean.ofReduceBool": (
        "LEAN_OF_REDUCE_BOOL",
        "Compiler trust axiom `Lean.ofReduceBool` (used by `native_decide`)",
    ),
    "ofReduceBool": (
        "LEAN_OF_REDUCE_BOOL",
        "Compiler trust axiom `ofReduceBool`",
    ),
    "Lean.trustCompiler": (
        "LEAN_TRUST_COMPILER",
        "Compiler trust axiom `Lean.trustCompiler`",
    ),
    "trustCompiler": (
        "LEAN_TRUST_COMPILER",
        "Compiler trust axiom `trustCompiler`",
    ),
    "sorryAx": (
        "PROOF_SORRY_AX",
        "Direct reference to unsound axiom `sorryAx`",
    ),
}

_LAKEFILE_LIB_SRCDIR_RE = re.compile(
    r"lean_lib\s+([A-Za-z0-9_.\u00ab\u00bb]+)\s+where\b(.*?)(?=\n(?:lean_lib|package|require|target|section|end|private|def|@\[)|\Z)",
    re.DOTALL,
)
_SRCDIR_ASSIGN_RE = re.compile(r'srcDir\s*:=\s*"([^"]+)"')


class NanodaState(StrEnum):
    """Tri-state representation of `enable_nanoda` in comparator challenge JSONs."""

    TRUE = "true"
    FALSE = "false"
    OMITTED = "omitted"


class ScanSeverity(StrEnum):
    """Severity scale for Spec-TCB and Proof-Soundness findings."""

    CRITICAL = "CRITICAL"
    HIGH = "HIGH"
    MEDIUM = "MEDIUM"
    LOW = "LOW"
    INFO = "INFO"


class TokenKind(StrEnum):
    """Token categories emitted by the Lean 4.34 state-machine lexer."""

    IDENT = "IDENT"
    STRING = "STRING"
    CHAR = "CHAR"
    NUMBER = "NUMBER"
    SYMBOL = "SYMBOL"
    NEWLINE = "NEWLINE"


@dataclass(frozen=True)
class LeanToken:
    """Single lexed token with exact 1-based line and 0-based column."""

    kind: TokenKind
    text: str
    line: int
    col: int
    is_quoted: bool = False


@dataclass(frozen=True)
class LeanImport:
    """Parsed Lean 4 / 4.34 import directive."""

    module: str
    line: int
    is_public: bool = False
    is_meta: bool = False
    is_all: bool = False


@dataclass(frozen=True)
class LeanDecl:
    """Parsed top-level or mutual-block Lean 4.34 declaration."""

    kind: str
    name: str
    qualified_name: str
    line: int
    modifiers: tuple[str, ...] = ()
    attributes: tuple[str, ...] = ()
    in_mutual: bool = False
    has_sorry: bool = False
    sorry_lines: tuple[int, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "name": self.name,
            "qualified_name": self.qualified_name,
            "line": self.line,
            "modifiers": list(self.modifiers),
            "attributes": list(self.attributes),
            "in_mutual": self.in_mutual,
            "has_sorry": self.has_sorry,
            "sorry_lines": list(self.sorry_lines),
        }


@dataclass(frozen=True)
class SpecFinding:
    """Single Spec-TCB audit signal inside a challenge transitive closure."""

    category: str
    severity: ScanSeverity
    file: str
    line: int
    symbol: str
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "category": self.category,
            "severity": self.severity.value,
            "file": self.file,
            "line": self.line,
            "symbol": self.symbol,
            "detail": self.detail,
        }


@dataclass(frozen=True)
class ProofSoundnessFinding:
    """Single Proof-Soundness loophole finding (solution / proof-file scan)."""

    category: str
    severity: ScanSeverity
    file: str
    line: int
    token: str
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "category": self.category,
            "severity": self.severity.value,
            "file": self.file,
            "line": self.line,
            "token": self.token,
            "detail": self.detail,
        }


@dataclass(frozen=True)
class LeanFileAnalysis:
    """Complete static analysis of a single `.lean` source file."""

    file_path: str
    total_lines: int
    code_loc: int
    has_module_header: bool
    imports: tuple[LeanImport, ...]
    declarations: tuple[LeanDecl, ...]
    set_options: tuple[tuple[int, str, str], ...]
    attribute_mutations: tuple[tuple[int, str, str], ...]
    unclosed_comment_depth: int
    spec_findings: tuple[SpecFinding, ...]
    proof_soundness_findings: tuple[ProofSoundnessFinding, ...]
    all_sorry_lines: tuple[int, ...]


@dataclass(frozen=True)
class ChallengeAuditRecord:
    """Aggregated Spec-TCB (and optional Proof-Soundness) audit for one challenge."""

    challenge_id: str
    json_path: str
    challenge_module: str
    solution_module: str
    theorem_names: tuple[str, ...]
    definition_names: tuple[str, ...]
    permitted_axioms: tuple[str, ...]
    enable_nanoda: NanodaState
    entry_file: str
    entry_file_exists: bool
    entry_file_loc: int
    spec_files_count: int
    spec_files: tuple[str, ...]
    spec_tcb_loc: int
    spec_total_lines: int
    bespoke_decl_count: int
    bespoke_decl_by_kind: dict[str, int]
    mathlib_import_count: int
    non_mathlib_imports: tuple[str, ...]
    oai_imports: tuple[str, ...]
    hodge_imports: tuple[str, ...]
    external_non_mathlib_imports: tuple[str, ...]
    uses_lean434_module_system: bool
    expected_stub_sorry_count: int
    unexpected_spec_sorry_count: int
    spec_findings: tuple[SpecFinding, ...]
    tcb_risk_score: int
    tcb_tier: str
    solution_files_scanned: int = 0
    proof_soundness_findings: tuple[ProofSoundnessFinding, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "challenge_id": self.challenge_id,
            "json_path": self.json_path,
            "challenge_module": self.challenge_module,
            "solution_module": self.solution_module,
            "theorem_names": list(self.theorem_names),
            "definition_names": list(self.definition_names),
            "permitted_axioms": list(self.permitted_axioms),
            "enable_nanoda": self.enable_nanoda.value,
            "entry_file": self.entry_file,
            "entry_file_exists": self.entry_file_exists,
            "entry_file_loc": self.entry_file_loc,
            "spec_files_count": self.spec_files_count,
            "spec_files": list(self.spec_files),
            "spec_tcb_loc": self.spec_tcb_loc,
            "spec_total_lines": self.spec_total_lines,
            "bespoke_decl_count": self.bespoke_decl_count,
            "bespoke_decl_by_kind": dict(self.bespoke_decl_by_kind),
            "mathlib_import_count": self.mathlib_import_count,
            "non_mathlib_imports": list(self.non_mathlib_imports),
            "oai_imports": list(self.oai_imports),
            "hodge_imports": list(self.hodge_imports),
            "external_non_mathlib_imports": list(self.external_non_mathlib_imports),
            "uses_lean434_module_system": self.uses_lean434_module_system,
            "expected_stub_sorry_count": self.expected_stub_sorry_count,
            "unexpected_spec_sorry_count": self.unexpected_spec_sorry_count,
            "spec_finding_count": len(self.spec_findings),
            "spec_findings": [f.to_dict() for f in self.spec_findings],
            "tcb_risk_score": self.tcb_risk_score,
            "tcb_tier": self.tcb_tier,
            "solution_files_scanned": self.solution_files_scanned,
            "proof_soundness_finding_count": len(self.proof_soundness_findings),
            "proof_soundness_findings": [f.to_dict() for f in self.proof_soundness_findings],
        }


@dataclass(frozen=True)
class RepoAttribution:
    """Apache-2.0, NOTICE, upstream commit SHA, and formalization.yaml provenance."""

    upstream_commit_sha: str
    lean_toolchain: str
    license_spdx: str
    formalization_yaml_present: bool
    formalization_review_verbatim: str
    formalization_automation_verbatim: str
    notice_files: dict[str, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "upstream_commit_sha": self.upstream_commit_sha,
            "lean_toolchain": self.lean_toolchain,
            "license_spdx": self.license_spdx,
            "formalization_yaml_present": self.formalization_yaml_present,
            "formalization_review_verbatim": self.formalization_review_verbatim,
            "formalization_automation_verbatim": self.formalization_automation_verbatim,
            "notice_files": dict(self.notice_files),
        }


@dataclass(frozen=True)
class SpecSkepticAtlas:
    """Complete multi-challenge Spec-TCB Atlas and audit summary."""

    schema_version: str
    repo_lean_dir: str
    attribution: RepoAttribution
    scan_solutions_enabled: bool
    summary: dict[str, Any]
    challenges: tuple[ChallengeAuditRecord, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "repo_lean_dir": self.repo_lean_dir,
            "attribution": self.attribution.to_dict(),
            "scan_solutions_enabled": self.scan_solutions_enabled,
            "summary": dict(self.summary),
            "challenges": [c.to_dict() for c in self.challenges],
        }


# ---------------------------------------------------------------------------
# 1. P0 True Lean 4.34 Character State-Machine Lexer
# ---------------------------------------------------------------------------


def _is_ident_start(ch: str) -> bool:
    if ch == "_" or ch.isalpha():
        return True
    cat = unicodedata.category(ch)
    return cat.startswith("L")


def _is_ident_cont(ch: str) -> bool:
    if ch in ("_", "'", "?", "!") or ch.isalnum():
        return True
    cat = unicodedata.category(ch)
    return cat[0] in ("L", "N", "M")


def _try_lex_raw_string(src: str, pos: int) -> tuple[int, int, int] | None:
    """If `src[pos:]` starts a Lean 4 raw string `r#"..."#`, return `(end_pos, newlines, col)`."""
    n = len(src)
    if src[pos] != "r":
        return None
    j = pos + 1
    hashes = 0
    while j < n and src[j] == "#":
        hashes += 1
        j += 1
    if hashes == 0 or j >= n or src[j] != '"':
        return None
    j += 1  # consume opening '"'
    newlines = 0
    col_after_last_nl = 0
    closing = '"' + ("#" * hashes)
    close_len = len(closing)
    while j < n:
        if src.startswith(closing, j):
            end_pos = j + close_len
            return end_pos, newlines, col_after_last_nl + close_len
        if src[j] == "\n":
            newlines += 1
            col_after_last_nl = 0
        else:
            col_after_last_nl += 1
        j += 1
    return n, newlines, col_after_last_nl


def _try_lex_char_literal(src: str, pos: int) -> int | None:
    """If `src[pos:]` is a Lean 4 char literal `'c'` or `'\\x'`, return end index."""
    n = len(src)
    if pos + 2 >= n or src[pos] != "'":
        return None
    nxt = src[pos + 1]
    if nxt in ("\n", "'"):
        return None
    if nxt == "\\":
        # Handle escape sequences: \n, \t, \', \", \\, \xHH, \uHHHH
        if pos + 3 >= n:
            return None
        esc = src[pos + 2]
        if esc == "x" and pos + 5 < n and src[pos + 5] == "'":
            return pos + 6
        if esc == "u" and pos + 7 < n and src[pos + 7] == "'":
            return pos + 8
        if src[pos + 3] == "'":
            return pos + 4
        return None
    if src[pos + 2] == "'":
        return pos + 3
    return None


def lex_lean4(source: str) -> tuple[list[LeanToken], int, int]:
    """Lex Lean 4.34 source with a true state machine before any declaration parsing.

    Returns `(tokens, code_loc, final_comment_depth)`.
    - Strips `--` line comments and arbitrarily nested `/- ... /- ... -/ ... -/` comments.
    - Tokenizes `"..."` escaped strings, `r#"..."#` raw strings, and `'...'` char literals.
    - Tokenizes `«...»` guillemet identifiers with `is_quoted=True`.
    - Computes exact `code_loc` (count of lines containing >= 1 real code token).
    """
    if not isinstance(source, str):
        raise ValidationError(f"source must be str, got {type(source).__name__}")
    src = source.replace("\r\n", "\n").replace("\r", "\n")
    n = len(src)
    i = 0
    line = 1
    col = 0
    comment_depth = 0
    tokens: list[LeanToken] = []
    code_lines: set[int] = set()

    while i < n:
        ch = src[i]

        # Inside nested block comment `/- ... -/`
        if comment_depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                comment_depth += 1
                i += 2
                col += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                comment_depth -= 1
                i += 2
                col += 2
            elif ch == "\n":
                tokens.append(LeanToken(TokenKind.NEWLINE, "\n", line, col))
                line += 1
                col = 0
                i += 1
            else:
                i += 1
                col += 1
            continue

        # Whitespace
        if ch in (" ", "\t", "\f", "\v"):
            i += 1
            col += 1
            continue

        if ch == "\n":
            tokens.append(LeanToken(TokenKind.NEWLINE, "\n", line, col))
            line += 1
            col = 0
            i += 1
            continue

        # Start of nested block comment `/-` (also covers `/--` and `/-!`)
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            comment_depth = 1
            i += 2
            col += 2
            continue

        # Start of line comment `--`
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            i += 2
            col += 2
            while i < n and src[i] != "\n":
                i += 1
                col += 1
            continue

        # Raw string literal `r#"..."#`
        if ch == "r":
            raw_res = _try_lex_raw_string(src, i)
            if raw_res is not None:
                end_pos, nl_count, end_col = raw_res
                start_line = line
                start_col = col
                tokens.append(LeanToken(TokenKind.STRING, src[i:end_pos], start_line, start_col))
                for ln in range(start_line, start_line + nl_count + 1):
                    code_lines.add(ln)
                line += nl_count
                col = end_col if nl_count > 0 else col + (end_pos - i)
                i = end_pos
                continue

        # Standard escaped string literal `"..."`
        if ch == '"':
            start_i = i
            start_line = line
            start_col = col
            i += 1
            col += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        line += 1
                        col = 0
                    else:
                        col += 2
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    col += 1
                    break
                if c == "\n":
                    line += 1
                    col = 0
                else:
                    col += 1
                i += 1
            tokens.append(LeanToken(TokenKind.STRING, src[start_i:i], start_line, start_col))
            for ln in range(start_line, line + 1):
                code_lines.add(ln)
            continue

        # Char literal `'c'` (only when not a trailing prime on an identifier)
        if ch == "'":
            prev_is_ident = i > 0 and (
                _is_ident_cont(src[i - 1]) or src[i - 1] == "\u00bb"
            )
            if not prev_is_ident:
                char_end = _try_lex_char_literal(src, i)
                if char_end is not None:
                    tokens.append(LeanToken(TokenKind.CHAR, src[i:char_end], line, col))
                    code_lines.add(line)
                    col += char_end - i
                    i = char_end
                    continue

        # Guillemet-quoted identifier `«...»`
        if ch == "\u00ab":
            start_i = i
            start_line = line
            start_col = col
            i += 1
            col += 1
            while i < n:
                c = src[i]
                if c == "\u00bb":
                    i += 1
                    col += 1
                    break
                if c == "\n":
                    line += 1
                    col = 0
                else:
                    col += 1
                i += 1
            tokens.append(
                LeanToken(TokenKind.IDENT, src[start_i:i], start_line, start_col, is_quoted=True)
            )
            for ln in range(start_line, line + 1):
                code_lines.add(ln)
            continue

        # Numeric literal
        if ch.isdigit():
            start_i = i
            start_col = col
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
                col += 1
            tokens.append(LeanToken(TokenKind.NUMBER, src[start_i:i], line, start_col))
            code_lines.add(line)
            continue

        # Identifier / Keyword
        if _is_ident_start(ch):
            start_i = i
            start_col = col
            i += 1
            col += 1
            while i < n and _is_ident_cont(src[i]):
                i += 1
                col += 1
            tokens.append(LeanToken(TokenKind.IDENT, src[start_i:i], line, start_col))
            code_lines.add(line)
            continue

        # Multi-character Lean symbols (`@[`, `:=`, `=>`, `<-`, `->`, `..`)
        if ch == "@" and i + 1 < n and src[i + 1] == "[":
            tokens.append(LeanToken(TokenKind.SYMBOL, "@[", line, col))
            code_lines.add(line)
            i += 2
            col += 2
            continue
        if ch == ":" and i + 1 < n and src[i + 1] == "=":
            tokens.append(LeanToken(TokenKind.SYMBOL, ":=", line, col))
            code_lines.add(line)
            i += 2
            col += 2
            continue
        if ch == "=" and i + 1 < n and src[i + 1] == ">":
            tokens.append(LeanToken(TokenKind.SYMBOL, "=>", line, col))
            code_lines.add(line)
            i += 2
            col += 2
            continue

        # Single-character symbol
        tokens.append(LeanToken(TokenKind.SYMBOL, ch, line, col))
        code_lines.add(line)
        i += 1
        col += 1

    return tokens, len(code_lines), comment_depth


# ---------------------------------------------------------------------------
# 2. Token-Stream Lean 4.34 Parser & Dual-Mode Loophole Analyzer
# ---------------------------------------------------------------------------


def _is_kw(tok: LeanToken, word: str) -> bool:
    return tok.kind == TokenKind.IDENT and not tok.is_quoted and tok.text == word


def _skip_newlines(tokens: list[LeanToken], idx: int) -> int:
    n = len(tokens)
    while idx < n and tokens[idx].kind == TokenKind.NEWLINE:
        idx += 1
    return idx


def _read_dotted_ident(tokens: list[LeanToken], idx: int) -> tuple[str, int]:
    """Read a Lean dotted name like `Foo.Bar.«baz-qux»` starting at `idx`."""
    n = len(tokens)
    if idx >= n or tokens[idx].kind != TokenKind.IDENT:
        return "", idx
    parts = [tokens[idx].text]
    idx += 1
    while (
        idx + 1 < n
        and tokens[idx].kind == TokenKind.SYMBOL
        and tokens[idx].text == "."
        and tokens[idx + 1].kind == TokenKind.IDENT
    ):
        parts.append(tokens[idx + 1].text)
        idx += 2
    return ".".join(parts), idx


def _parse_bracket_attrs(tokens: list[LeanToken], idx: int) -> tuple[list[str], str, int]:
    """Parse balanced `[...]` or `@[...]` attribute list starting at token `idx`.

    `tokens[idx]` must be `@[` or `[`. Returns `(attr_names, raw_text, next_idx)`.
    """
    n = len(tokens)
    depth = 1
    idx += 1
    collected: list[LeanToken] = []
    while idx < n and depth > 0:
        tok = tokens[idx]
        if tok.kind == TokenKind.SYMBOL and tok.text in ("[", "@["):
            depth += 1
        elif tok.kind == TokenKind.SYMBOL and tok.text == "]":
            depth -= 1
            if depth == 0:
                idx += 1
                break
        if depth > 0 and tok.kind != TokenKind.NEWLINE:
            collected.append(tok)
        idx += 1

    # Split top-level comma-separated entries inside [...]
    entries: list[list[LeanToken]] = [[]]
    sub_depth = 0
    for tok in collected:
        if tok.kind == TokenKind.SYMBOL and tok.text in ("(", "[", "{"):
            sub_depth += 1
        elif tok.kind == TokenKind.SYMBOL and tok.text in (")", "]", "}"):
            sub_depth = max(0, sub_depth - 1)
        if sub_depth == 0 and tok.kind == TokenKind.SYMBOL and tok.text == ",":
            entries.append([])
        else:
            entries[-1].append(tok)

    attr_names: list[str] = []
    for ent in entries:
        if not ent:
            continue
        # Handle leading `-`, `local`, `scoped`, `global`
        prefix = ""
        k = 0
        while k < len(ent) and (
            (ent[k].kind == TokenKind.SYMBOL and ent[k].text == "-")
            or (
                ent[k].kind == TokenKind.IDENT
                and not ent[k].is_quoted
                and ent[k].text in ("local", "scoped", "global")
            )
        ):
            if ent[k].text == "-":
                prefix += "-"
            else:
                prefix += ent[k].text + " "
            k += 1
        if k < len(ent) and ent[k].kind == TokenKind.IDENT:
            name, _ = _read_dotted_ident(ent, k)
            attr_names.append((prefix + name).strip())

    raw_text = " ".join(t.text for t in collected)
    return attr_names, raw_text, idx


def _extract_attr_hazards(
    attr_names: list[str],
    raw_attr_text: str,
    file_label: str,
    line: int,
    spec_findings: list[SpecFinding],
    proof_findings: list[ProofSoundnessFinding],
) -> None:
    """Detect `@[implemented_by]`, `@[extern]`, and instance attribute mutations."""
    for attr in attr_names:
        base = attr.split()[-1].lstrip("-").rsplit(".", 1)[-1].strip("\u00ab\u00bb")
        if base == "implemented_by":
            spec_findings.append(
                SpecFinding(
                    category="IMPLEMENTED_BY_ATTR",
                    severity=ScanSeverity.CRITICAL,
                    file=file_label,
                    line=line,
                    symbol=f"@[{raw_attr_text}]",
                    detail="Attribute `implemented_by` overrides kernel definition at runtime.",
                )
            )
            proof_findings.append(
                ProofSoundnessFinding(
                    category="IMPLEMENTED_BY_ATTR",
                    severity=ScanSeverity.CRITICAL,
                    file=file_label,
                    line=line,
                    token=f"@[{raw_attr_text}]",
                    detail="Attribute `implemented_by` overrides kernel definition at runtime.",
                )
            )
        elif base == "extern":
            spec_findings.append(
                SpecFinding(
                    category="EXTERN_ATTR",
                    severity=ScanSeverity.CRITICAL,
                    file=file_label,
                    line=line,
                    symbol=f"@[{raw_attr_text}]",
                    detail="Attribute `extern` binds to external native code outside the kernel.",
                )
            )
            proof_findings.append(
                ProofSoundnessFinding(
                    category="EXTERN_ATTR",
                    severity=ScanSeverity.CRITICAL,
                    file=file_label,
                    line=line,
                    token=f"@[{raw_attr_text}]",
                    detail="Attribute `extern` binds to external native code outside the kernel.",
                )
            )


def _scan_tokens_for_proof_soundness(
    tokens: list[LeanToken],
    file_label: str,
) -> list[ProofSoundnessFinding]:
    """Scan a lexed Lean 4.34 token stream for ALL proof-soundness loopholes."""
    findings: list[ProofSoundnessFinding] = []
    n = len(tokens)
    i = 0
    while i < n:
        tok = tokens[i]
        if tok.kind == TokenKind.IDENT:
            prev_is_dot = (
                i > 0
                and tokens[i - 1].kind == TokenKind.SYMBOL
                and tokens[i - 1].text == "."
            )
            # Check dotted identifier chains first (e.g. Lean.ofReduceBool, Lean.trustCompiler),
            # stripping Lean guillemets so `Lean.«ofReduceBool»` cannot evade detection.
            dotted, end_idx = _read_dotted_ident(tokens, i)
            if "." in dotted:
                unquoted_dotted = ".".join(p.strip("\u00ab\u00bb") for p in dotted.split("."))
                matched_dotted = False
                for suffix, (cat, detail) in _SOUNDNESS_DOTTED_SUFFIXES.items():
                    if unquoted_dotted == suffix or unquoted_dotted.endswith("." + suffix):
                        findings.append(
                            ProofSoundnessFinding(
                                category=cat,
                                severity=ScanSeverity.CRITICAL,
                                file=file_label,
                                line=tok.line,
                                token=dotted,
                                detail=detail,
                            )
                        )
                        matched_dotted = True
                        break
                if matched_dotted:
                    i = end_idx
                    continue

            if not prev_is_dot:
                unquoted_tok = tok.text.strip("\u00ab\u00bb")
                if unquoted_tok in ("sorryAx", "ofReduceBool", "trustCompiler"):
                    cat, detail = _SOUNDNESS_DOTTED_SUFFIXES[unquoted_tok]
                    findings.append(
                        ProofSoundnessFinding(
                            category=cat,
                            severity=ScanSeverity.CRITICAL,
                            file=file_label,
                            line=tok.line,
                            token=tok.text,
                            detail=detail,
                        )
                    )
                elif not tok.is_quoted and tok.text in _SOUNDNESS_EXACT_TOKENS:
                    cat, detail = _SOUNDNESS_EXACT_TOKENS[tok.text]
                    findings.append(
                        ProofSoundnessFinding(
                            category=cat,
                            severity=ScanSeverity.CRITICAL,
                            file=file_label,
                            line=tok.line,
                            token=tok.text,
                            detail=detail,
                        )
                    )
                elif not tok.is_quoted and tok.text == "axiom":
                    # Check command-level `axiom` (start of line or preceded by modifier / `in`)
                    at_start = (
                        i == 0
                        or tokens[i - 1].kind == TokenKind.NEWLINE
                        or (
                            tokens[i - 1].kind == TokenKind.IDENT
                            and not tokens[i - 1].is_quoted
                            and (
                                tokens[i - 1].text in _DECL_MODIFIERS
                                or tokens[i - 1].text == "in"
                            )
                        )
                        or (
                            tokens[i - 1].kind == TokenKind.SYMBOL
                            and tokens[i - 1].text in ("]", ";")
                        )
                    )
                    if at_start:
                        ax_name, _ = _read_dotted_ident(tokens, i + 1)
                        findings.append(
                            ProofSoundnessFinding(
                                category="AXIOM_DECL",
                                severity=ScanSeverity.CRITICAL,
                                file=file_label,
                                line=tok.line,
                                token=f"axiom {ax_name}".strip(),
                                detail=(
                                    "Custom `axiom` declaration introduces unverified assumption."
                                ),
                            )
                        )
        i += 1
    return findings


def parse_lean4_source(source: str, *, file_label: str = "<memory>") -> LeanFileAnalysis:
    """Parse Lean 4.34 source using the state-machine lexer and token-stream parser."""
    tokens, code_loc, final_comment_depth = lex_lean4(source)
    total_lines = source.replace("\r\n", "\n").replace("\r", "\n").count("\n") + (
        1 if source else 0
    )

    has_module_header = False
    imports: list[LeanImport] = []
    declarations: list[LeanDecl] = []
    set_options: list[tuple[int, str, str]] = []
    attribute_mutations: list[tuple[int, str, str]] = []
    spec_findings: list[SpecFinding] = []
    proof_findings = _scan_tokens_for_proof_soundness(tokens, file_label)

    # Track namespace / section / mutual stack: entries are (kind, parts_tuple)
    scope_stack: list[tuple[str, tuple[str, ...]]] = []
    mutual_depth = 0
    seen_non_header_cmd = False

    pending_attrs: list[str] = []
    pending_modifiers: list[str] = []

    # Track each declaration and the currently active enclosing declaration for `sorry` attribution
    decl_records: list[dict[str, Any]] = []
    current_decl: dict[str, Any] | None = None
    all_sorry_lines: list[int] = []

    def current_namespace() -> str:
        parts: list[str] = []
        for skind, sparts in scope_stack:
            if skind == "namespace":
                parts.extend(sparts)
        return ".".join(parts)

    n = len(tokens)
    i = 0
    at_cmd_start = True

    while i < n:
        tok = tokens[i]

        if tok.kind == TokenKind.NEWLINE:
            at_cmd_start = True
            i += 1
            continue

        # Track raw `sorry` lines across the file (for associating with enclosing decl)
        if _is_kw(tok, "sorry"):
            prev_is_dot = (
                i > 0
                and tokens[i - 1].kind == TokenKind.SYMBOL
                and tokens[i - 1].text == "."
            )
            if not prev_is_dot:
                all_sorry_lines.append(tok.line)
                if current_decl is not None:
                    current_decl["sorry_lines"].append(tok.line)

        if not at_cmd_start:
            # Handle inline `in` after `attribute`/`set_option`/`open` already handled below,
            # or `@[...]` appearing mid-stream if ever needed for implemented_by/extern
            if tok.kind == TokenKind.SYMBOL and tok.text == "@[":
                attr_names, raw_attr, next_i = _parse_bracket_attrs(tokens, i)
                _extract_attr_hazards(
                    attr_names, raw_attr, file_label, tok.line, spec_findings, proof_findings
                )
                i = next_i
                continue
            i += 1
            continue

        # --- Command-start position ---

        # 1. Attribute block `@[...]`
        if tok.kind == TokenKind.SYMBOL and tok.text == "@[":
            attr_names, raw_attr, next_i = _parse_bracket_attrs(tokens, i)
            pending_attrs.extend(attr_names)
            _extract_attr_hazards(
                attr_names, raw_attr, file_label, tok.line, spec_findings, proof_findings
            )
            i = next_i
            # After `@[...]`, stay in command-start position for the following modifier/decl!
            at_cmd_start = True
            continue

        # 2. Lean 4.34 `module` header (must precede imports/declarations, standalone on line)
        if not seen_non_header_cmd and not imports and _is_kw(tok, "module"):
            nxt = i + 1
            if nxt >= n or tokens[nxt].kind == TokenKind.NEWLINE:
                has_module_header = True
                i = nxt
                at_cmd_start = True
                continue

        # 3. Lean 4 / 4.34 `import` directives (`[public|private] [meta] import [all] Mod.Path`)
        if _is_kw(tok, "import") or (
            tok.kind == TokenKind.IDENT
            and not tok.is_quoted
            and tok.text in ("public", "private", "meta")
        ):
            # Look ahead on the same line to see if this is an import statement
            j = i
            imp_public = False
            imp_meta = False
            while j < n and tokens[j].kind == TokenKind.IDENT and not tokens[j].is_quoted:
                w = tokens[j].text
                if w == "public":
                    imp_public = True
                    j += 1
                elif w == "private":
                    j += 1
                elif w == "meta":
                    imp_meta = True
                    j += 1
                else:
                    break
            if j < n and _is_kw(tokens[j], "import"):
                j += 1
                imp_all = False
                if j < n and _is_kw(tokens[j], "all"):
                    imp_all = True
                    j += 1
                mod_name, j = _read_dotted_ident(tokens, j)
                if mod_name:
                    imports.append(
                        LeanImport(
                            module=mod_name,
                            line=tok.line,
                            is_public=imp_public,
                            is_meta=imp_meta,
                            is_all=imp_all,
                        )
                    )
                pending_attrs.clear()
                pending_modifiers.clear()
                i = j
                at_cmd_start = False
                continue

        # 4. Prefix `attribute [...] target ... [in ...]`
        if _is_kw(tok, "attribute"):
            seen_non_header_cmd = True
            j = _skip_newlines(tokens, i + 1)
            if j < n and tokens[j].kind == TokenKind.SYMBOL and tokens[j].text == "[":
                attr_names, raw_attr, j = _parse_bracket_attrs(tokens, j)
                _extract_attr_hazards(
                    attr_names, raw_attr, file_label, tok.line, spec_findings, proof_findings
                )
                target_parts: list[str] = []
                found_in = False
                while j < n and tokens[j].kind != TokenKind.NEWLINE:
                    if _is_kw(tokens[j], "in"):
                        found_in = True
                        j += 1
                        break
                    target_parts.append(tokens[j].text)
                    j += 1
                target_str = " ".join(target_parts).strip()
                attribute_mutations.append((tok.line, raw_attr, target_str))
                for aname in attr_names:
                    norm = aname.replace(" ", "")
                    if "instance" in norm:
                        spec_findings.append(
                            SpecFinding(
                                category="ATTRIBUTE_INSTANCE_MUTATION",
                                severity=ScanSeverity.MEDIUM,
                                file=file_label,
                                line=tok.line,
                                symbol=f"attribute [{raw_attr}] {target_str}".strip(),
                                detail="Typeclass instance registry mutated via `attribute`.",
                            )
                        )
                i = j
                if found_in:
                    # Stay in command-start mode for whatever follows `in`!
                    at_cmd_start = True
                else:
                    pending_attrs.clear()
                    pending_modifiers.clear()
                    at_cmd_start = False
                continue

        # 5. `set_option opt val [in ...]`
        if _is_kw(tok, "set_option"):
            seen_non_header_cmd = True
            j = i + 1
            opt_name, j = _read_dotted_ident(tokens, j)
            val_parts: list[str] = []
            found_in = False
            while j < n and tokens[j].kind != TokenKind.NEWLINE:
                if _is_kw(tokens[j], "in"):
                    found_in = True
                    j += 1
                    break
                val_parts.append(tokens[j].text)
                j += 1
            opt_val = " ".join(val_parts).strip()
            if opt_name:
                set_options.append((tok.line, opt_name, opt_val))
                sev = (
                    ScanSeverity.MEDIUM
                    if (
                        opt_name.startswith("backward.")
                        or (
                            opt_name in ("autoImplicit", "relaxedAutoImplicit")
                            and opt_val == "true"
                        )
                        or (opt_name in ("hygiene", "warningAsError") and opt_val == "false")
                    )
                    else ScanSeverity.INFO
                )
                spec_findings.append(
                    SpecFinding(
                        category="SET_OPTION",
                        severity=sev,
                        file=file_label,
                        line=tok.line,
                        symbol=f"set_option {opt_name} {opt_val}".strip(),
                        detail=f"Elaboration option modified: `{opt_name} {opt_val}`.",
                    )
                )
            i = j
            if found_in:
                at_cmd_start = True
            else:
                pending_attrs.clear()
                pending_modifiers.clear()
                at_cmd_start = False
            continue

        # 6. `open ... in ...` (scoped open preceding a declaration on the same line)
        if _is_kw(tok, "open"):
            seen_non_header_cmd = True
            j = i + 1
            found_in = False
            while j < n and tokens[j].kind != TokenKind.NEWLINE:
                if _is_kw(tokens[j], "in"):
                    found_in = True
                    j += 1
                    break
                j += 1
            i = j
            at_cmd_start = found_in
            continue

        # 7. Scope commands: `namespace`, `section`, `mutual`, `end`
        if _is_kw(tok, "namespace"):
            seen_non_header_cmd = True
            if tok.col == 0:
                current_decl = None
            ns_name, j = _read_dotted_ident(tokens, i + 1)
            if ns_name:
                scope_stack.append(("namespace", tuple(ns_name.split("."))))
            pending_attrs.clear()
            pending_modifiers.clear()
            i = j
            at_cmd_start = False
            continue

        if _is_kw(tok, "section"):
            seen_non_header_cmd = True
            if tok.col == 0:
                current_decl = None
            sec_name, j = _read_dotted_ident(tokens, i + 1)
            scope_stack.append(("section", tuple(sec_name.split(".")) if sec_name else ()))
            pending_attrs.clear()
            pending_modifiers.clear()
            i = j
            at_cmd_start = False
            continue

        if _is_kw(tok, "mutual"):
            seen_non_header_cmd = True
            if tok.col == 0:
                current_decl = None
            scope_stack.append(("mutual", ()))
            mutual_depth += 1
            pending_attrs.clear()
            pending_modifiers.clear()
            i += 1
            at_cmd_start = False
            continue

        if _is_kw(tok, "end"):
            if tok.col == 0:
                current_decl = None
            end_name, j = _read_dotted_ident(tokens, i + 1)
            if scope_stack:
                if not end_name:
                    popped_kind, _ = scope_stack.pop()
                    if popped_kind == "mutual":
                        mutual_depth = max(0, mutual_depth - 1)
                else:
                    end_parts = tuple(end_name.split("."))
                    # Pop matching namespace/section from top of stack
                    top_kind, top_parts = scope_stack[-1]
                    if top_kind == "mutual":
                        scope_stack.pop()
                        mutual_depth = max(0, mutual_depth - 1)
                    elif top_parts == end_parts:
                        scope_stack.pop()
                    elif (
                        len(top_parts) > len(end_parts)
                        and top_parts[-len(end_parts) :] == end_parts
                    ):
                        scope_stack[-1] = (top_kind, top_parts[: -len(end_parts)])
                    else:
                        scope_stack.pop()
            pending_attrs.clear()
            pending_modifiers.clear()
            i = j
            at_cmd_start = False
            continue

        # 8. Declaration modifiers (`private`, `protected`, `public`, `noncomputable`,
        #    `partial`, `unsafe`, `local`, `scoped`, `meta`, `nonrec`)
        if (
            tok.kind == TokenKind.IDENT
            and not tok.is_quoted
            and tok.text in _DECL_MODIFIERS
        ):
            # Look ahead to ensure this modifier precedes another modifier, `@[`, `section`,
            # `attribute`, `notation`/`macro`/`syntax`, or a declaration keyword.
            nxt = _skip_newlines(tokens, i + 1)
            if nxt < n:
                nt = tokens[nxt]
                valid_follow = (
                    (nt.kind == TokenKind.SYMBOL and nt.text == "@[")
                    or (
                        nt.kind == TokenKind.IDENT
                        and not nt.is_quoted
                        and (
                            nt.text in _DECL_MODIFIERS
                            or nt.text in _BESPOKE_DECL_KEYWORDS
                            or nt.text in ("section", "attribute", "example", "initialize")
                        )
                    )
                )
                if valid_follow:
                    if tok.text not in pending_modifiers:
                        pending_modifiers.append(tok.text)
                    i += 1
                    at_cmd_start = True
                    continue

        # 9. Declarations (`structure`, `class`, `inductive`, `abbrev`, `def`, `opaque`,
        #    `axiom`, `theorem`, `lemma`, `instance`, `notation`, `macro`, `syntax`, `elab`, ...)
        if (
            tok.kind == TokenKind.IDENT
            and not tok.is_quoted
            and tok.text in _BESPOKE_DECL_KEYWORDS
        ):
            # Guard infix/prefix/postfix notation commands vs fields like `prefix : List α`
            if tok.text in ("prefix", "postfix", "infix", "infixl", "infixr"):
                nxt_i = i + 1
                is_fixity_cmd = False
                if nxt_i < n and tokens[nxt_i].kind == TokenKind.STRING:
                    is_fixity_cmd = True
                elif (
                    nxt_i + 1 < n
                    and tokens[nxt_i].kind == TokenKind.SYMBOL
                    and tokens[nxt_i].text == ":"
                    and (
                        tokens[nxt_i + 1].kind == TokenKind.NUMBER
                        or (
                            tokens[nxt_i + 1].kind == TokenKind.IDENT
                            and tokens[nxt_i + 1].text in ("max", "min", "arg", "lead")
                        )
                    )
                ):
                    is_fixity_cmd = True
                if not is_fixity_cmd:
                    at_cmd_start = False
                    i += 1
                    continue
            seen_non_header_cmd = True
            kind = tok.text
            decl_line = tok.line
            mods = tuple(pending_modifiers)
            attrs = tuple(pending_attrs)
            pending_attrs.clear()
            pending_modifiers.clear()

            # Read declaration name (handling optional `:prec` on notation/macro/syntax or
            # anonymous `instance : Type := ...`)
            j = i + 1
            if kind in _SYNTAX_DECL_KEYWORDS:
                # Extract an informative label from the syntax/macro/notation header
                label_tokens: list[str] = []
                k = j
                while k < n and tokens[k].kind != TokenKind.NEWLINE and len(label_tokens) < 6:
                    if tokens[k].kind == TokenKind.SYMBOL and tokens[k].text == "=>":
                        break
                    label_tokens.append(tokens[k].text)
                    k += 1
                decl_name = " ".join(label_tokens).strip() or f"<anonymous_{kind}_{decl_line}>"
            elif kind == "instance":
                # Instance may be `instance [attr] name ... : Type` or anonymous `instance : Type`
                if j < n and tokens[j].kind == TokenKind.SYMBOL and tokens[j].text == "@[":
                    extra_attrs, raw_extra, j = _parse_bracket_attrs(tokens, j)
                    attrs = attrs + tuple(extra_attrs)
                    _extract_attr_hazards(
                        extra_attrs, raw_extra, file_label, decl_line, spec_findings, proof_findings
                    )
                if j < n and tokens[j].kind == TokenKind.IDENT and not _is_kw(tokens[j], "where"):
                    cand_name, next_j = _read_dotted_ident(tokens, j)
                    # Check if this ident is actually the name or already part of type
                    decl_name = cand_name
                    j = next_j
                else:
                    decl_name = f"<anonymous_instance_{decl_line}>"
            else:
                # Handle optional `abbrev`/`def`/`theorem` name (may have `.{u, v}` universe params)
                cand_name, next_j = _read_dotted_ident(tokens, j)
                if cand_name:
                    decl_name = cand_name
                    j = next_j
                else:
                    decl_name = f"<anonymous_{kind}_{decl_line}>"

            ns = current_namespace()
            if decl_name.startswith("_root_."):
                qualified_name = decl_name[len("_root_.") :]
            elif ns and not decl_name.startswith("<anonymous_"):
                qualified_name = f"{ns}.{decl_name}"
            else:
                qualified_name = decl_name

            new_decl = {
                "kind": kind,
                "name": decl_name,
                "qualified_name": qualified_name,
                "line": decl_line,
                "modifiers": mods,
                "attributes": attrs,
                "in_mutual": mutual_depth > 0,
                "sorry_lines": [],
            }
            decl_records.append(new_decl)
            current_decl = new_decl

            # Emit Spec-TCB risk signals for high-scrutiny declaration kinds/modifiers
            if kind == "axiom":
                spec_findings.append(
                    SpecFinding(
                        category="SPEC_AXIOM",
                        severity=ScanSeverity.CRITICAL,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=f"Custom `axiom {qualified_name}` inside Spec-TCB.",
                    )
                )
            if kind == "opaque":
                spec_findings.append(
                    SpecFinding(
                        category="SPEC_OPAQUE",
                        severity=ScanSeverity.HIGH,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=f"`opaque {qualified_name}` hides definition from unfolding.",
                    )
                )
            if "partial" in mods:
                spec_findings.append(
                    SpecFinding(
                        category="SPEC_PARTIAL",
                        severity=ScanSeverity.HIGH,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=f"`partial {kind} {qualified_name}` is non-terminating / opaque.",
                    )
                )
            if "unsafe" in mods:
                spec_findings.append(
                    SpecFinding(
                        category="SPEC_UNSAFE",
                        severity=ScanSeverity.CRITICAL,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=f"`unsafe {kind} {qualified_name}` bypasses kernel checks.",
                    )
                )
            if kind == "instance" and "local" in mods:
                spec_findings.append(
                    SpecFinding(
                        category="LOCAL_INSTANCE",
                        severity=ScanSeverity.LOW,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=f"`local instance {qualified_name}` alters local typeclass search.",
                    )
                )
            elif kind == "instance" and "scoped" in mods:
                spec_findings.append(
                    SpecFinding(
                        category="SCOPED_INSTANCE",
                        severity=ScanSeverity.LOW,
                        file=file_label,
                        line=decl_line,
                        symbol=qualified_name,
                        detail=(
                            f"`scoped instance {qualified_name}` alters scoped typeclass search."
                        ),
                    )
                )
            if kind in ("macro", "macro_rules"):
                spec_findings.append(
                    SpecFinding(
                        category="CUSTOM_MACRO",
                        severity=ScanSeverity.MEDIUM,
                        file=file_label,
                        line=decl_line,
                        symbol=decl_name,
                        detail=f"Custom `{kind}` can rewrite statement surface syntax.",
                    )
                )
            elif kind in ("syntax", "elab", "elab_rules", "declare_syntax_cat"):
                spec_findings.append(
                    SpecFinding(
                        category="CUSTOM_SYNTAX",
                        severity=ScanSeverity.MEDIUM,
                        file=file_label,
                        line=decl_line,
                        symbol=decl_name,
                        detail=f"Custom `{kind}` extension modifies parser/elaborator.",
                    )
                )
            elif kind in ("notation", "prefix", "infix", "infixl", "infixr", "postfix"):
                spec_findings.append(
                    SpecFinding(
                        category="CUSTOM_NOTATION",
                        severity=ScanSeverity.LOW,
                        file=file_label,
                        line=decl_line,
                        symbol=decl_name,
                        detail=f"Custom `{kind}` notation in spec closure.",
                    )
                )

            i = j
            at_cmd_start = False
            continue

        # Any other token at command start clears stale pending modifiers; top-level
        # non-declaration commands (`example`, `#check`, `#eval`, etc.) end the active decl.
        if tok.kind == TokenKind.IDENT and not tok.is_quoted:
            seen_non_header_cmd = True
            if tok.col == 0 and tok.text in ("example", "initialize", "variable", "universe"):
                current_decl = None
        elif tok.kind == TokenKind.SYMBOL and tok.text == "#" and tok.col == 0:
            current_decl = None
        pending_attrs.clear()
        pending_modifiers.clear()
        at_cmd_start = False
        i += 1

    for rec in decl_records:
        slines = tuple(rec["sorry_lines"])
        declarations.append(
            LeanDecl(
                kind=rec["kind"],
                name=rec["name"],
                qualified_name=rec["qualified_name"],
                line=rec["line"],
                modifiers=rec["modifiers"],
                attributes=rec["attributes"],
                in_mutual=rec["in_mutual"],
                has_sorry=bool(slines),
                sorry_lines=slines,
            )
        )

    return LeanFileAnalysis(
        file_path=file_label,
        total_lines=total_lines,
        code_loc=code_loc,
        has_module_header=has_module_header,
        imports=tuple(imports),
        declarations=tuple(declarations),
        set_options=tuple(set_options),
        attribute_mutations=tuple(attribute_mutations),
        unclosed_comment_depth=final_comment_depth,
        spec_findings=tuple(spec_findings),
        proof_soundness_findings=tuple(proof_findings),
        all_sorry_lines=tuple(all_sorry_lines),
    )


def scan_proof_soundness(
    source: str, *, file_label: str = "<memory>"
) -> tuple[ProofSoundnessFinding, ...]:
    """Run strict Proof-Soundness loophole scan on Lean 4.34 source text."""
    analysis = parse_lean4_source(source, file_label=file_label)
    return analysis.proof_soundness_findings


def audit_proof_file(path: Path | str) -> tuple[ProofSoundnessFinding, ...]:
    """Read-only Proof-Soundness loophole audit of a single `.lean` file."""
    if not isinstance(path, (str, Path)):
        raise ValidationError(f"path must be Path or str, got {type(path).__name__}")
    resolved = Path(path).resolve()
    if not resolved.is_file():
        raise ValidationError(f"Lean proof file does not exist: {path}")
    text = resolved.read_text(encoding="utf-8", errors="replace")
    return scan_proof_soundness(text, file_label=resolved.name)


# ---------------------------------------------------------------------------
# 3. 505-Challenge Discovery, Transitive Import Closure & Attribution Reader
# ---------------------------------------------------------------------------


def _parse_enable_nanoda(raw_data: dict[str, Any], json_label: str) -> NanodaState:
    """Handle tri-state `enable_nanoda`: true | false | omitted (never KeyError)."""
    if "enable_nanoda" not in raw_data:
        return NanodaState.OMITTED
    val = raw_data["enable_nanoda"]
    if val is True:
        return NanodaState.TRUE
    if val is False:
        return NanodaState.FALSE
    raise ValidationError(
        f"{json_label}: enable_nanoda must be bool when present, got {type(val).__name__}"
    )


def _discover_lakefile_src_dirs(lean_dir: Path) -> dict[str, Path]:
    """Parse `lean_lib <Name> where ... srcDir := "..."` entries from `lakefile.lean`."""
    mapping: dict[str, Path] = {}
    # Built-in fallback for HodgeConjecture preserved source root
    hodge_fallback = lean_dir / "ComparatorChallenges" / "HodgeConjectureCMAbelianVarieties"
    if hodge_fallback.is_dir():
        mapping["HodgeConjecture"] = hodge_fallback

    lakefile = lean_dir / "lakefile.lean"
    if not lakefile.is_file():
        return mapping
    txt = lakefile.read_text(encoding="utf-8", errors="replace")
    for m in _LAKEFILE_LIB_SRCDIR_RE.finditer(txt):
        lib_name = m.group(1).strip("\u00ab\u00bb")
        body = m.group(2)
        sm = _SRCDIR_ASSIGN_RE.search(body)
        if sm:
            src_rel = sm.group(1).strip()
            candidate = (lean_dir / src_rel).resolve()
            try:
                candidate.relative_to(lean_dir.resolve())
            except ValueError:
                continue
            if candidate.is_dir():
                mapping[lib_name] = candidate
    return mapping


def _parse_str_list(raw_data: dict[str, Any], key: str, json_label: str) -> tuple[str, ...]:
    """Validate an optional JSON list of strings (rejecting bare str, bool, or mixed types)."""
    val = raw_data.get(key)
    if val is None:
        return ()
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise ValidationError(f"{json_label}: {key} must be a list of strings")
    return tuple(val)


def _resolve_local_module(
    lean_dir: Path,
    module_name: str,
    src_dir_map: dict[str, Path],
) -> Path | None:
    """Resolve a Lean module path to a local `.lean` file strictly inside `lean_dir`."""
    clean_parts = [p.strip("\u00ab\u00bb") for p in module_name.split(".") if p]
    if not clean_parts:
        return None
    for part in clean_parts:
        if (
            not part
            or part in (".", "..")
            or "/" in part
            or "\\" in part
            or ":" in part
            or "\x00" in part
        ):
            return None
    rel_file = Path(*clean_parts).with_suffix(".lean")
    lean_root = lean_dir.resolve()

    def _safe_existing_file(candidate: Path) -> Path | None:
        resolved = candidate.resolve()
        try:
            resolved.relative_to(lean_root)
        except ValueError:
            return None
        return resolved if resolved.is_file() else None

    direct = _safe_existing_file(lean_root / rel_file)
    if direct is not None:
        return direct

    # Check longest matching `lean_lib` prefix from lakefile.lean `srcDir` mappings
    for prefix_len in range(len(clean_parts), 0, -1):
        prefix = ".".join(clean_parts[:prefix_len])
        if prefix in src_dir_map:
            cand = _safe_existing_file(src_dir_map[prefix] / rel_file)
            if cand is not None:
                return cand
    return None


def _read_git_head_sha(repo_root: Path) -> str:
    """Read pinned git HEAD commit SHA purely via filesystem (zero subprocesses)."""
    git_dir = repo_root / ".git"
    head_file = git_dir / "HEAD"
    if not head_file.is_file():
        return "<UNKNOWN_COMMIT_SHA>"
    head_txt = head_file.read_text(encoding="utf-8", errors="replace").strip()
    if not head_txt.startswith("ref: "):
        return head_txt
    ref_rel = head_txt[5:].strip()
    ref_file = git_dir / ref_rel
    if ref_file.is_file():
        return ref_file.read_text(encoding="utf-8", errors="replace").strip()
    packed = git_dir / "packed-refs"
    if packed.is_file():
        for line in packed.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("#") or " " not in line:
                continue
            sha, ref = line.split(" ", 1)
            if ref.strip() == ref_rel:
                return sha.strip()
    return f"<UNRESOLVED:{ref_rel}>"


def _extract_yaml_block(yaml_text: str, top_key: str) -> str:
    """Extract a verbatim top-level YAML block (`review:` or `automation:`)."""
    lines = yaml_text.replace("\r\n", "\n").splitlines()
    out: list[str] = []
    capturing = False
    for line in lines:
        if not capturing:
            if line.startswith(f"{top_key}:"):
                capturing = True
                out.append(line)
        else:
            if line and not line[0].isspace() and not line.startswith("#"):
                break
            if line.strip() == "":
                break
            out.append(line)
    return "\n".join(out).strip()


def _read_repo_attribution(lean_dir: Path) -> RepoAttribution:
    """Collect Apache-2.0 license, NOTICE files, HEAD SHA, toolchain, and formalization.yaml."""
    repo_root = lean_dir.parent if (lean_dir.parent / ".git").exists() else lean_dir
    commit_sha = _read_git_head_sha(repo_root)

    toolchain_path = lean_dir / "lean-toolchain"
    lean_toolchain = (
        toolchain_path.read_text(encoding="utf-8", errors="replace").strip()
        if toolchain_path.is_file()
        else "<UNKNOWN_TOOLCHAIN>"
    )

    license_spdx = "Apache-2.0"
    for cand in (lean_dir / "LICENSE", repo_root / "LICENSE"):
        if cand.is_file():
            head_txt = cand.read_text(encoding="utf-8", errors="replace")[:500]
            if "Apache License" in head_txt and "Version 2.0" in head_txt:
                license_spdx = "Apache-2.0"
                break

    fyaml_path = lean_dir / "formalization.yaml"
    fyaml_present = fyaml_path.is_file()
    review_verbatim = ""
    automation_verbatim = ""
    if fyaml_present:
        fyaml_text = fyaml_path.read_text(encoding="utf-8", errors="replace")
        review_verbatim = _extract_yaml_block(fyaml_text, "review")
        automation_verbatim = _extract_yaml_block(fyaml_text, "automation")

    notice_files: dict[str, str] = {}
    cc_dir = lean_dir / "ComparatorChallenges"
    search_roots = [lean_dir]
    if repo_root != lean_dir and (repo_root / "NOTICE").is_file():
        notice_files["NOTICE"] = (repo_root / "NOTICE").read_text(
            encoding="utf-8", errors="replace"
        ).strip()
    for root in search_roots:
        for np in sorted(root.rglob("NOTICE")):
            if np.is_file():
                rel = np.relative_to(lean_dir).as_posix()
                notice_files[rel] = np.read_text(encoding="utf-8", errors="replace").strip()
    if not notice_files and cc_dir.is_dir():
        hodge_notice = cc_dir / "HodgeConjectureCMAbelianVarieties" / "NOTICE"
        if hodge_notice.is_file():
            rel = hodge_notice.relative_to(lean_dir).as_posix()
            notice_files[rel] = hodge_notice.read_text(encoding="utf-8", errors="replace").strip()

    return RepoAttribution(
        upstream_commit_sha=commit_sha,
        lean_toolchain=lean_toolchain,
        license_spdx=license_spdx,
        formalization_yaml_present=fyaml_present,
        formalization_review_verbatim=review_verbatim,
        formalization_automation_verbatim=automation_verbatim,
        notice_files=notice_files,
    )


def _matches_target_decl(
    decl: LeanDecl,
    target_names: set[str],
    target_short_names: set[str],
    *,
    is_entry_file: bool,
) -> bool:
    """Return True if `decl` is one of the challenge's declared target theorem/definition stubs."""
    if decl.qualified_name in target_names or decl.name in target_names:
        return True
    for tgt in target_names:
        if tgt.endswith("." + decl.qualified_name) or decl.qualified_name.endswith("." + tgt):
            return True
    if is_entry_file and decl.kind in ("theorem", "lemma") and decl.name in target_short_names:
        return True
    return False


def _compute_tcb_risk(
    *,
    spec_tcb_loc: int,
    spec_files_count: int,
    bespoke_decl_count: int,
    oai_import_count: int,
    spec_findings: tuple[SpecFinding, ...],
    unexpected_spec_sorry_count: int,
) -> tuple[int, str]:
    """Compute a deterministic Spec-TCB triage score and tier."""
    score = 0
    score += min(40, spec_tcb_loc // 50)
    score += min(25, max(0, spec_files_count - 1) * 2)
    score += min(20, bespoke_decl_count // 5)
    if oai_import_count > 0:
        score += 15 + min(15, oai_import_count * 3)
    if unexpected_spec_sorry_count > 0:
        score += 25 * unexpected_spec_sorry_count

    has_critical = False
    for f in spec_findings:
        if f.severity == ScanSeverity.CRITICAL:
            score += 35
            has_critical = True
        elif f.severity == ScanSeverity.HIGH:
            score += 15
        elif f.severity == ScanSeverity.MEDIUM:
            score += 4
        elif f.severity == ScanSeverity.LOW:
            score += 1

    if (
        has_critical
        or unexpected_spec_sorry_count > 0
        or spec_tcb_loc >= 2000
        or oai_import_count > 0
    ):
        tier = "CRITICAL_TCB"
    elif spec_tcb_loc >= 400 or spec_files_count > 1 or bespoke_decl_count >= 20:
        tier = "HEAVY"
    elif spec_tcb_loc >= 100 or bespoke_decl_count >= 5:
        tier = "MODERATE"
    else:
        tier = "MINIMAL"
    return score, tier


def _traverse_local_closure(
    lean_dir: Path,
    root_module: str,
    src_dir_map: dict[str, Path],
    file_cache: dict[Path, LeanFileAnalysis],
) -> tuple[list[tuple[Path, LeanFileAnalysis]], int, set[str], set[str]]:
    """BFS over all local non-Mathlib/Std/Init imports starting at `root_module`."""
    root_path = _resolve_local_module(lean_dir, root_module, src_dir_map)
    if root_path is None:
        return [], 0, set(), set()

    visited: set[Path] = set()
    ordered: list[tuple[Path, LeanFileAnalysis]] = []
    queue: deque[Path] = deque([root_path])
    mathlib_import_count = 0
    non_mathlib_imports: set[str] = set()
    external_non_mathlib_imports: set[str] = set()

    while queue:
        cur = queue.popleft()
        if cur in visited:
            continue
        visited.add(cur)

        analysis = file_cache.get(cur)
        if analysis is None:
            rel_label = cur.relative_to(lean_dir).as_posix()
            text = cur.read_text(encoding="utf-8", errors="replace")
            analysis = parse_lean4_source(text, file_label=rel_label)
            file_cache[cur] = analysis
        ordered.append((cur, analysis))

        for imp in analysis.imports:
            root_seg = imp.module.split(".", 1)[0].strip("\u00ab\u00bb")
            if root_seg in STD_AND_MATHLIB_ROOTS:
                mathlib_import_count += 1
                continue
            non_mathlib_imports.add(imp.module)
            resolved = _resolve_local_module(lean_dir, imp.module, src_dir_map)
            if resolved is not None:
                if resolved not in visited:
                    queue.append(resolved)
            else:
                external_non_mathlib_imports.add(imp.module)

    return ordered, mathlib_import_count, non_mathlib_imports, external_non_mathlib_imports


def audit_lean_repo(
    lean_dir: Path | str,
    *,
    scan_solutions: bool = False,
) -> SpecSkepticAtlas:
    """Run full read-only Spec-TCB Atlas scan over all `ComparatorChallenges/**/*.json`."""
    if not isinstance(lean_dir, (str, Path)):
        raise ValidationError(f"lean_dir must be Path or str, got {type(lean_dir).__name__}")
    if not isinstance(scan_solutions, bool):
        raise ValidationError("scan_solutions must be a bool")
    root = Path(lean_dir).resolve()
    if not root.is_dir():
        raise ValidationError(f"lean_dir does not exist or is not a directory: {lean_dir}")
    cc_dir = root / "ComparatorChallenges"
    if not cc_dir.is_dir():
        raise ValidationError(f"ComparatorChallenges directory not found under {root}")

    attribution = _read_repo_attribution(root)
    src_dir_map = _discover_lakefile_src_dirs(root)
    file_cache: dict[Path, LeanFileAnalysis] = {}

    json_paths = sorted(cc_dir.rglob("*.json"))
    records: list[ChallengeAuditRecord] = []
    unique_spec_files: set[str] = set()

    for jpath in json_paths:
        rel_json = jpath.relative_to(root).as_posix()
        rel_under_cc = jpath.relative_to(cc_dir).with_suffix("").as_posix()
        try:
            raw = json.loads(jpath.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            raise ValidationError(f"{rel_json}: invalid JSON: {exc}") from exc
        if not isinstance(raw, dict):
            raise ValidationError(f"{rel_json}: expected JSON object")

        challenge_module = validate_non_empty_str(
            raw.get("challenge_module"), f"{rel_json}.challenge_module", max_len=256
        )
        raw_sol = raw.get("solution_module")
        if raw_sol is None:
            solution_module = ""
        elif isinstance(raw_sol, str):
            solution_module = raw_sol.strip()
        else:
            raise ValidationError(
                f"{rel_json}: solution_module must be str or null, got {type(raw_sol).__name__}"
            )
        theorem_names = _parse_str_list(raw, "theorem_names", rel_json)
        definition_names = _parse_str_list(raw, "definition_names", rel_json)
        permitted_axioms = _parse_str_list(raw, "permitted_axioms", rel_json)
        enable_nanoda = _parse_enable_nanoda(raw, rel_json)

        target_names = set(theorem_names) | set(definition_names)
        target_short_names = {t.rsplit(".", 1)[-1] for t in target_names}

        closure, mathlib_cnt, non_mathlib, external_non_mathlib = _traverse_local_closure(
            root, challenge_module, src_dir_map, file_cache
        )

        entry_exists = bool(closure)
        entry_file = closure[0][1].file_path if entry_exists else ""
        entry_loc = closure[0][1].code_loc if entry_exists else 0

        spec_files_list: list[str] = []
        spec_tcb_loc = 0
        spec_total_lines = 0
        bespoke_by_kind: Counter[str] = Counter()
        spec_findings: list[SpecFinding] = []
        uses_mod_sys = False
        expected_stub_sorries = 0
        unexpected_spec_sorries = 0

        for idx, (_fpath, analysis) in enumerate(closure):
            is_entry = idx == 0
            spec_files_list.append(analysis.file_path)
            unique_spec_files.add(analysis.file_path)
            spec_tcb_loc += analysis.code_loc
            spec_total_lines += analysis.total_lines

            if analysis.has_module_header or any(imp.is_public for imp in analysis.imports):
                uses_mod_sys = True

            spec_findings.extend(analysis.spec_findings)

            # Check each declaration: separate target challenge stubs from bespoke Spec-TCB decls
            accounted_sorry_lines: set[int] = set()
            for decl in analysis.declarations:
                is_target = _matches_target_decl(
                    decl, target_names, target_short_names, is_entry_file=is_entry
                )
                if not is_target:
                    bespoke_by_kind[decl.kind] += 1
                if decl.has_sorry:
                    accounted_sorry_lines.update(decl.sorry_lines)
                    if is_target and is_entry:
                        expected_stub_sorries += len(decl.sorry_lines)
                    else:
                        for sline in decl.sorry_lines:
                            unexpected_spec_sorries += 1
                            spec_findings.append(
                                SpecFinding(
                                    category="UNEXPECTED_SPEC_SORRY",
                                    severity=ScanSeverity.CRITICAL,
                                    file=analysis.file_path,
                                    line=sline,
                                    symbol=decl.qualified_name,
                                    detail=(
                                        f"Non-target `{decl.kind} {decl.qualified_name}` "
                                        "in Spec-TCB closure contains `sorry`."
                                    ),
                                )
                            )
                if "expose" in decl.attributes:
                    uses_mod_sys = True

            # Check any `sorry` outside a recognized declaration block
            for sline in analysis.all_sorry_lines:
                if sline not in accounted_sorry_lines:
                    unexpected_spec_sorries += 1
                    spec_findings.append(
                        SpecFinding(
                            category="UNEXPECTED_SPEC_SORRY",
                            severity=ScanSeverity.CRITICAL,
                            file=analysis.file_path,
                            line=sline,
                            symbol="<top-level>",
                            detail="Unscoped `sorry` found in Spec-TCB closure.",
                        )
                    )

            # Also flag `admit`, `sorryAx`, `native_decide`, `ofReduceBool`, `trustCompiler`
            # if they ever appear inside a Spec-TCB file!
            for pf in analysis.proof_soundness_findings:
                if pf.category in (
                    "PROOF_ADMIT",
                    "PROOF_SORRY_AX",
                    "NATIVE_DECIDE",
                    "LEAN_OF_REDUCE_BOOL",
                    "LEAN_TRUST_COMPILER",
                ):
                    spec_findings.append(
                        SpecFinding(
                            category=f"SPEC_{pf.category}",
                            severity=ScanSeverity.CRITICAL,
                            file=pf.file,
                            line=pf.line,
                            symbol=pf.token,
                            detail=f"Soundness hazard inside Spec-TCB: {pf.detail}",
                        )
                    )

        bespoke_total = sum(bespoke_by_kind.values())
        oai_imports = tuple(sorted(m for m in non_mathlib if m == "OAI" or m.startswith("OAI.")))
        hodge_imports = tuple(
            sorted(
                m
                for m in non_mathlib
                if m == "HodgeConjecture" or m.startswith("HodgeConjecture.")
            )
        )
        spec_findings_tuple = tuple(spec_findings)

        risk_score, tier = _compute_tcb_risk(
            spec_tcb_loc=spec_tcb_loc,
            spec_files_count=len(spec_files_list),
            bespoke_decl_count=bespoke_total,
            oai_import_count=len(oai_imports),
            spec_findings=spec_findings_tuple,
            unexpected_spec_sorry_count=unexpected_spec_sorries,
        )

        # Optional Proof-Soundness scan over `solution_module` transitive closure
        sol_files_scanned = 0
        sol_findings: list[ProofSoundnessFinding] = []
        if scan_solutions and solution_module:
            sol_closure, _, _, _ = _traverse_local_closure(
                root, solution_module, src_dir_map, file_cache
            )
            sol_files_scanned = len(sol_closure)
            for _spath, s_analysis in sol_closure:
                sol_findings.extend(s_analysis.proof_soundness_findings)

        records.append(
            ChallengeAuditRecord(
                challenge_id=rel_under_cc,
                json_path=rel_json,
                challenge_module=challenge_module,
                solution_module=solution_module,
                theorem_names=theorem_names,
                definition_names=definition_names,
                permitted_axioms=permitted_axioms,
                enable_nanoda=enable_nanoda,
                entry_file=entry_file,
                entry_file_exists=entry_exists,
                entry_file_loc=entry_loc,
                spec_files_count=len(spec_files_list),
                spec_files=tuple(spec_files_list),
                spec_tcb_loc=spec_tcb_loc,
                spec_total_lines=spec_total_lines,
                bespoke_decl_count=bespoke_total,
                bespoke_decl_by_kind=dict(sorted(bespoke_by_kind.items())),
                mathlib_import_count=mathlib_cnt,
                non_mathlib_imports=tuple(sorted(non_mathlib)),
                oai_imports=oai_imports,
                hodge_imports=hodge_imports,
                external_non_mathlib_imports=tuple(sorted(external_non_mathlib)),
                uses_lean434_module_system=uses_mod_sys,
                expected_stub_sorry_count=expected_stub_sorries,
                unexpected_spec_sorry_count=unexpected_spec_sorries,
                spec_findings=spec_findings_tuple,
                tcb_risk_score=risk_score,
                tcb_tier=tier,
                solution_files_scanned=sol_files_scanned,
                proof_soundness_findings=tuple(sol_findings),
            )
        )

    # Aggregate summary metrics
    nanoda_counts = {
        "true": sum(1 for r in records if r.enable_nanoda == NanodaState.TRUE),
        "false": sum(1 for r in records if r.enable_nanoda == NanodaState.FALSE),
        "omitted": sum(1 for r in records if r.enable_nanoda == NanodaState.OMITTED),
    }
    tier_counts = Counter(r.tcb_tier for r in records)
    finding_counts: Counter[str] = Counter()
    for r in records:
        for f in r.spec_findings:
            finding_counts[f.category] += 1

    locs = sorted(r.spec_tcb_loc for r in records)
    p90_idx = int(0.9 * (len(locs) - 1)) if locs else 0
    top_by_loc = sorted(
        records, key=lambda r: (-r.spec_tcb_loc, -r.spec_files_count, r.challenge_id)
    )
    oai_importers = [r.challenge_id for r in records if r.oai_imports]
    hodge_importers = [r.challenge_id for r in records if r.hodge_imports]
    multi_file_specs = [r.challenge_id for r in records if r.spec_files_count > 1]
    mod_sys_count = sum(1 for r in records if r.uses_lean434_module_system)
    unexpected_sorry_challenges = [
        r.challenge_id for r in records if r.unexpected_spec_sorry_count > 0
    ]

    summary: dict[str, Any] = {
        "total_challenges": len(records),
        "enable_nanoda_counts": nanoda_counts,
        "total_unique_spec_files": len(unique_spec_files),
        "multi_file_spec_challenges": len(multi_file_specs),
        "total_spec_tcb_loc_sum": sum(locs),
        "total_bespoke_declarations_sum": sum(r.bespoke_decl_count for r in records),
        "median_spec_tcb_loc": statistics.median(locs) if locs else 0,
        "p90_spec_tcb_loc": locs[p90_idx] if locs else 0,
        "max_spec_tcb_loc": top_by_loc[0].spec_tcb_loc if top_by_loc else 0,
        "max_spec_tcb_challenge": top_by_loc[0].challenge_id if top_by_loc else "",
        "challenges_with_oai_imports": oai_importers,
        "challenges_with_hodge_imports": hodge_importers,
        "challenges_using_lean434_module_system": mod_sys_count,
        "challenges_with_unexpected_spec_sorry": unexpected_sorry_challenges,
        "tcb_tier_counts": dict(sorted(tier_counts.items())),
        "spec_finding_counts_by_category": dict(sorted(finding_counts.items())),
        "top_10_by_spec_tcb_loc": [
            {
                "challenge_id": r.challenge_id,
                "spec_files_count": r.spec_files_count,
                "spec_tcb_loc": r.spec_tcb_loc,
                "bespoke_decl_count": r.bespoke_decl_count,
                "enable_nanoda": r.enable_nanoda.value,
                "tcb_tier": r.tcb_tier,
                "oai_imports": list(r.oai_imports),
            }
            for r in top_by_loc[:10]
        ],
    }

    if scan_solutions:
        sol_finding_counts: Counter[str] = Counter()
        for r in records:
            for pf in r.proof_soundness_findings:
                sol_finding_counts[pf.category] += 1
        summary["proof_soundness_finding_counts"] = dict(sorted(sol_finding_counts.items()))
        summary["challenges_with_proof_soundness_findings"] = sum(
            1 for r in records if r.proof_soundness_findings
        )

    return SpecSkepticAtlas(
        schema_version=SCHEMA_VERSION,
        repo_lean_dir=str(root),
        attribution=attribution,
        scan_solutions_enabled=scan_solutions,
        summary=summary,
        challenges=tuple(records),
    )


# ---------------------------------------------------------------------------
# 4. Apache-2.0 Compliant Markdown Report Renderer & Output Writer
# ---------------------------------------------------------------------------


def render_markdown_report(atlas: SpecSkepticAtlas, *, top_n: int = 30) -> str:
    """Render an Apache-2.0 compliant Spec-TCB Atlas Markdown report."""
    top_n = validate_positive_int(top_n, "top_n", min_value=1)
    s = atlas.summary
    attr = atlas.attribution
    nanoda = s["enable_nanoda_counts"]
    tiers = s["tcb_tier_counts"]
    findings_by_cat = s["spec_finding_counts_by_category"]

    ranked = sorted(
        atlas.challenges,
        key=lambda r: (-r.spec_tcb_loc, -r.spec_files_count, -r.bespoke_decl_count, r.challenge_id),
    )

    lines: list[str] = [
        "# Spec-Skeptic Automated Lean 4.34 Spec-TCB Atlas Report",
        "",
        "> [!IMPORTANT]",
        "> **Apache-2.0 §6 Non-Endorsement & Trademark Disclaimer:** This report is an",
        "> independent, read-only static analysis produced by `diffguard-verify spec-skeptic`.",
        "> In accordance with Section 6 of the Apache License, Version 2.0, trade names and",
        "> repository names are cited solely to identify the origin of the audited work.",
        "> This analysis is **not** affiliated with, sponsored by, or endorsed by OpenAI,",
        "> The Formal Conjectures Authors, or the Mathlib community.",
        "",
        "## 1. Provenance, Toolchain & Verbatim Upstream Review Status",
        "",
        f"- **Audited Lean Directory:** `{atlas.repo_lean_dir}`",
        f"- **Pinned Upstream Commit SHA:** `{attr.upstream_commit_sha}`",
        f"- **Lean Toolchain:** `{attr.lean_toolchain}`",
        f"- **Upstream License:** `{attr.license_spdx}`",
        f"- **Schema Version:** `{atlas.schema_version}`",
        f"- **Proof-Soundness Solution Scan Enabled:** `{atlas.scan_solutions_enabled}`",
        "",
        "### Verbatim `lean/formalization.yaml` Metadata",
        "",
        "```yaml",
        attr.formalization_automation_verbatim or "automation: <not found>",
        "",
        attr.formalization_review_verbatim or "review: <not found>",
        "```",
        "",
        "## 2. Executive 505-Challenge Spec-TCB Summary",
        "",
        "| Metric | Value |",
        "| --- | ---: |",
        f"| Total Discovered Challenges (`rglob(\"*.json\")`) | **{s['total_challenges']}** |",
        f"| `enable_nanoda == true` | {nanoda['true']} |",
        f"| `enable_nanoda == false` | {nanoda['false']} |",
        f"| `enable_nanoda` omitted | {nanoda['omitted']} |",
        f"| Total Unique Spec Files (Full Transitive Non-Mathlib Closure) | "
        f"**{s['total_unique_spec_files']}** |",
        f"| Multi-File Spec Closures (`spec_files_count > 1`) | "
        f"{s['multi_file_spec_challenges']} |",
        f"| Sum of Spec-TCB Code LOC (Across All Challenges) | "
        f"{s['total_spec_tcb_loc_sum']:,} |",
        f"| Sum of Bespoke Non-Target Spec Declarations | "
        f"{s['total_bespoke_declarations_sum']:,} |",
        f"| Median / P90 / Max Spec-TCB Code LOC | "
        f"{s['median_spec_tcb_loc']} / {s['p90_spec_tcb_loc']} / "
        f"**{s['max_spec_tcb_loc']:,}** (`{s['max_spec_tcb_challenge']}`) |",
        f"| Challenges Importing `OAI.*` in Spec Closure | "
        f"{len(s['challenges_with_oai_imports'])} |",
        f"| Challenges Importing `HodgeConjecture.*` in Spec Closure | "
        f"{len(s['challenges_with_hodge_imports'])} |",
        f"| Challenges Using Lean 4.34 Module System (`module`/`public import`/`@[expose]`) | "
        f"{s['challenges_using_lean434_module_system']} |",
        f"| Challenges With Unexpected Non-Target Spec `sorry` | "
        f"{len(s['challenges_with_unexpected_spec_sorry'])} |",
        "",
        "### TCB Triage Tier Distribution",
        "",
        "| Tier | Challenge Count |",
        "| --- | ---: |",
    ]

    for tier_name in ("CRITICAL_TCB", "HEAVY", "MODERATE", "MINIMAL"):
        lines.append(f"| `{tier_name}` | {tiers.get(tier_name, 0)} |")

    lines.extend(
        [
            "",
            "### Spec-TCB Signal Counts Across Transitive Closures",
            "",
            "| Signal Category | Occurrences |",
            "| --- | ---: |",
        ]
    )
    if findings_by_cat:
        for cat, cnt in findings_by_cat.items():
            lines.append(f"| `{cat}` | {cnt} |")
    else:
        lines.append("| *(none)* | 0 |")

    lines.extend(
        [
            "",
            "## 3. Non-Mathlib Local Library Imports (`OAI.*` / `HodgeConjecture.*`)",
            "",
        ]
    )
    non_math_records = [
        r for r in ranked if r.oai_imports or r.hodge_imports or r.spec_files_count > 1
    ]
    if non_math_records:
        lines.extend(
            [
                "| Challenge | Spec Files | Spec TCB LOC | Bespoke Decls | "
                "Nanoda | `OAI.*` Imports | `HodgeConjecture.*` Imports |",
                "| --- | ---: | ---: | ---: | --- | ---: | ---: |",
            ]
        )
        for r in non_math_records:
            lines.append(
                f"| `{r.challenge_id}` | {r.spec_files_count} | {r.spec_tcb_loc:,} | "
                f"{r.bespoke_decl_count:,} | `{r.enable_nanoda.value}` | "
                f"{len(r.oai_imports)} | {len(r.hodge_imports)} |"
            )
    else:
        lines.append("*(None detected.)*")

    lines.extend(
        [
            "",
            f"## 4. Top {min(top_n, len(ranked))} Challenges by Transitive Spec-TCB Code LOC",
            "",
            "| Rank | Challenge | Tier | Spec Files | Spec TCB LOC | Bespoke Decls | "
            "Nanoda | Spec Signals |",
            "| ---: | --- | --- | ---: | ---: | ---: | --- | ---: |",
        ]
    )
    for rank_idx, r in enumerate(ranked[:top_n], start=1):
        lines.append(
            f"| {rank_idx} | `{r.challenge_id}` | `{r.tcb_tier}` | {r.spec_files_count} | "
            f"{r.spec_tcb_loc:,} | {r.bespoke_decl_count:,} | `{r.enable_nanoda.value}` | "
            f"{len(r.spec_findings)} |"
        )

    lines.extend(
        [
            "",
            "## 5. Apache-2.0 License & Upstream `NOTICE` Attribution",
            "",
            f"Upstream formalization files analyzed read-only are licensed under "
            f"**{attr.license_spdx}** (Apache License, Version 2.0, "
            f"https://www.apache.org/licenses/LICENSE-2.0).",
            "",
        ]
    )
    if attr.notice_files:
        for rel_notice, body in sorted(attr.notice_files.items()):
            lines.extend(
                [
                    f"### Retained Notice: `{rel_notice}`",
                    "",
                    "```text",
                    body,
                    "```",
                    "",
                ]
            )
    else:
        lines.append("*(No `NOTICE` files found under the audited Lean directory.)*")
        lines.append("")

    return "\n".join(lines)


def write_atlas_outputs(
    atlas: SpecSkepticAtlas,
    *,
    out_json: Path | str | None = None,
    out_md: Path | str | None = None,
    top_n: int = 30,
) -> tuple[Path | None, Path | None]:
    """Write UTF-8 LF-only JSON atlas and/or Markdown report to disk."""
    top_n = validate_positive_int(top_n, "top_n", min_value=1)
    written_json: Path | None = None
    written_md: Path | None = None
    if out_json is not None:
        p_json = Path(out_json)
        p_json.parent.mkdir(parents=True, exist_ok=True)
        p_json.write_text(
            json.dumps(atlas.to_dict(), indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        written_json = p_json
    if out_md is not None:
        p_md = Path(out_md)
        p_md.parent.mkdir(parents=True, exist_ok=True)
        p_md.write_text(
            render_markdown_report(atlas, top_n=top_n),
            encoding="utf-8",
            newline="\n",
        )
        written_md = p_md
    return written_json, written_md
