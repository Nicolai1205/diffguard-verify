"""OSS-Fuzz Defensive Triage ($500-$45,000/merged PR) Local Fuzz-to-PR Pipeline.

Capabilities:
1. Parses C, C++, and Rust parser source code / diffs using a string- and
   comment-aware brace-balanced extractor alongside OSS-Fuzz Fuzz Introspector
   coverage statistics to rank uncovered parser entrypoints by deterministic
   bug-density heuristics (pointer arithmetic, `memcpy`/`strcpy`, integer casts
   into `malloc`, unchecked loop lengths, recursive descent depth, Rust `unsafe`).
2. Fetches and caches OSS-Fuzz Fuzz Introspector coverage JSON via stdlib
   `urllib.request` (with injectable transport for deterministic offline testing).
3. Generates clean libFuzzer (`LLVMFuzzerTestOneInput`) or Rust `cargo-fuzz`
   harness templates, seed corpus plans, local CPU ASan/UBSan compile commands,
   and a human-in-the-loop PR quality checklist.
"""

from __future__ import annotations

import json
import re
import time
import urllib.parse
import urllib.request
from collections.abc import Callable
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path
from typing import Any

from diffguard_verify.validators import (
    ValidationError,
    sanitize_header_value,
    validate_finite_float,
    validate_non_empty_str,
    validate_positive_int,
    validate_safe_path,
)

_SAFE_IDENT_RE = re.compile(r"[^A-Za-z0-9_]")
_PROJECT_SLUG_RE = re.compile(r"^[A-Za-z0-9_.-]{1,128}$")

_C_CONTROL_KEYWORDS = frozenset(
    {
        "if",
        "for",
        "while",
        "switch",
        "catch",
        "else",
        "do",
        "return",
        "sizeof",
        "alignof",
        "typeof",
        "decltype",
        "static_assert",
        "defined",
    }
)
_C_QUALIFIED_NAME_RE = re.compile(
    r"(?:[A-Za-z_][A-Za-z0-9_]*(?:\s*<[^>]*>)?\s*::\s*)*~?[A-Za-z_][A-Za-z0-9_]*$"
)
_RUST_FN_KW_RE = re.compile(r"\bfn\s+(?P<name>[A-Za-z_][A-Za-z0-9_]*)")

# Bug-density heuristic pattern table: (category, weight, compiled_regex)
_C_HEURISTICS: tuple[tuple[str, float, re.Pattern[str]], ...] = (
    (
        "unsafe_memory_copy",
        3.5,
        re.compile(r"\b(?:memcpy|memmove|strcpy|strncpy|strcat|strncat|sprintf|vsprintf|gets)\s*\("),
    ),
    (
        "int_cast_malloc",
        3.2,
        re.compile(
            r"\b(?:malloc|calloc|realloc|alloca)\s*\([^;\n]*"
            r"(?:\(\s*(?:size_t|int|unsigned|uint32_t|int32_t|uint16_t)\s*\)|[\*\+])"
        ),
    ),
    (
        "pointer_arithmetic",
        2.0,
        re.compile(
            r"(?:\*[A-Za-z_][A-Za-z0-9_]*\s*(?:\+\+|--)|"
            r"[A-Za-z_][A-Za-z0-9_]*\s*(?:\+=|-=)\s*[A-Za-z0-9_]+|"
            r"\*\s*\(\s*[A-Za-z_][A-Za-z0-9_]*\s*[\+\-])"
        ),
    ),
    (
        "unchecked_loop_length",
        2.4,
        re.compile(
            r"\b(?:for|while)\s*\([^)]*(?:len|size|count|n|end|eof|ptr|\*p)[^)]*\)"
        ),
    ),
)

_RUST_HEURISTICS: tuple[tuple[str, float, re.Pattern[str]], ...] = (
    (
        "rust_unsafe_block",
        3.5,
        re.compile(r"\bunsafe\s*\{|\bfrom_raw_parts(?:_mut)?\s*\(|\bget_unchecked(?:_mut)?\s*\("),
    ),
    (
        "unsafe_memory_copy",
        3.2,
        re.compile(r"\b(?:copy_nonoverlapping|copy|write_bytes)\s*\("),
    ),
    (
        "pointer_arithmetic",
        2.2,
        re.compile(r"\.(?:offset|wrapping_offset|add|sub|byte_add)\s*\("),
    ),
    (
        "unchecked_loop_length",
        2.0,
        re.compile(r"\b(?:while|for)\b[^\n]*(?:len|bytes|slice|pos|idx|cursor)"),
    ),
)


class SourceLanguage(StrEnum):
    """Supported parser source languages for OSS-Fuzz Defensive Triage."""

    C = "c"
    CPP = "cpp"
    RUST = "rust"


@dataclass(frozen=True)
class CoverageStat:
    """Fuzz Introspector-style per-function coverage and complexity record."""

    function_name: str
    file_path: str
    cyclomatic_complexity: int = 1
    runtime_coverage_pct: float = 0.0
    reached_by_fuzzers: int = 0

    def __post_init__(self) -> None:
        validate_non_empty_str(self.function_name, "function_name", max_len=256)
        validate_non_empty_str(self.file_path, "file_path", max_len=512)
        validate_positive_int(self.cyclomatic_complexity, "cyclomatic_complexity")
        validate_finite_float(
            self.runtime_coverage_pct,
            "runtime_coverage_pct",
            min_value=0.0,
            max_value=100.0,
        )
        if isinstance(self.reached_by_fuzzers, bool) or not isinstance(
            self.reached_by_fuzzers, int
        ):
            raise ValidationError("reached_by_fuzzers must be a non-negative int")
        if self.reached_by_fuzzers < 0:
            raise ValidationError("reached_by_fuzzers must be >= 0")


@dataclass(frozen=True)
class RiskSignal:
    """Single static bug-density signal detected inside a parser function."""

    category: str
    count: int
    weight: float
    sample_line: str

    def __post_init__(self) -> None:
        validate_non_empty_str(self.category, "signal.category", max_len=64)
        validate_positive_int(self.count, "signal.count")
        validate_finite_float(self.weight, "signal.weight", min_value=0.0, allow_zero=False)
        validate_non_empty_str(self.sample_line, "signal.sample_line", max_len=512)


@dataclass(frozen=True)
class FuzzTargetCandidate:
    """Ranked parser entrypoint candidate for local libFuzzer / cargo-fuzz harvesting."""

    function_name: str
    file_path: str
    language: SourceLanguage
    signature: str
    bug_density_score: float
    priority_score: float
    runtime_coverage_pct: float
    reached_by_fuzzers: int
    signals: tuple[RiskSignal, ...]


@dataclass(frozen=True)
class FuzzHarnessBundle:
    """Complete local fuzzing harness, compile/run commands, corpus plan, and PR checklist."""

    target: FuzzTargetCandidate
    harness_filename: str
    harness_source: str
    compile_command: str
    run_command: str
    seed_corpus_plan: tuple[str, ...]
    pr_quality_checklist: tuple[str, ...]
    written_path: Path | None = None


def _first_present(mapping: dict[str, Any], *keys: str, default: Any = None) -> Any:
    for key in keys:
        if key in mapping and mapping[key] is not None:
            return mapping[key]
    return default


def _parse_coverage_pct(raw: Any) -> float:
    if isinstance(raw, bool):
        raise ValidationError("runtime_coverage_pct must not be bool")
    if isinstance(raw, str):
        cleaned = raw.strip()
        if cleaned.endswith("%"):
            cleaned = cleaned[:-1].strip()
        try:
            val = float(cleaned)
        except ValueError as exc:
            raise ValidationError(f"Invalid coverage percentage string: {raw!r}") from exc
        return validate_finite_float(val, "runtime_coverage_pct", min_value=0.0, max_value=100.0)
    return validate_finite_float(raw, "runtime_coverage_pct", min_value=0.0, max_value=100.0)


def _parse_complexity(raw: Any) -> int:
    if isinstance(raw, bool) or not isinstance(raw, int):
        raise ValidationError(
            f"cyclomatic_complexity must be an int, got {type(raw).__name__}"
        )
    if raw < 0:
        raise ValidationError(f"cyclomatic_complexity must be >= 0, got {raw}")
    return max(1, raw)


def parse_fuzz_introspector_summary(summary: dict[str, Any]) -> list[CoverageStat]:
    """Parse canonical OSS-Fuzz Fuzz Introspector JSON or snake/camel test schemas.

    Supports both canonical OSS-Fuzz keys (`all-functions`, `Function name`,
    `Function filename`, `Cyclomatic complexity`, `Reached by Fuzzers`,
    `Runtime code coverage`) and camel/snake-case schemas.
    """
    if not isinstance(summary, dict):
        raise ValidationError("summary must be a dict")

    raw_funcs = _first_present(
        summary,
        "all-functions",
        "all_functions",
        "allFunctions",
        "functions",
        default=None,
    )
    if raw_funcs is None and isinstance(summary.get("MergedProjectProfile"), dict):
        raw_funcs = _first_present(
            summary["MergedProjectProfile"],
            "all-functions",
            "all_functions",
            "functions",
            default=None,
        )
    if raw_funcs is None:
        raw_funcs = []
    if not isinstance(raw_funcs, list):
        raise ValidationError("summary functions entry must be a list")

    stats: list[CoverageStat] = []
    for item in raw_funcs:
        if not isinstance(item, dict):
            raise ValidationError("Each function entry in Fuzz Introspector summary must be a dict")
        name = _first_present(
            item,
            "Function name",
            "function_name",
            "functionName",
            "name",
        )
        file_path = _first_present(
            item,
            "Function filename",
            "function_filename",
            "functionFilename",
            "file_path",
            "filePath",
            "filename",
            default="unknown",
        )
        if isinstance(file_path, str) and not file_path.strip():
            file_path = "unknown"
        raw_complexity = _first_present(
            item,
            "Cyclomatic complexity",
            "cyclomatic_complexity",
            "cyclomaticComplexity",
            default=1,
        )
        complexity = _parse_complexity(raw_complexity)

        raw_cov = _first_present(
            item,
            "Runtime code coverage",
            "runtime_coverage_pct",
            "runtimeCodeCoverage",
            "code_coverage",
            "codeCoverage",
            default=0.0,
        )
        cov = _parse_coverage_pct(raw_cov)

        fuzzers = _first_present(
            item,
            "Reached by Fuzzers",
            "reached_by_fuzzers",
            "reachedByFuzzers",
            default=0,
        )
        if isinstance(fuzzers, list):
            fuzzers = len(fuzzers)
        stats.append(
            CoverageStat(
                function_name=name,
                file_path=file_path,
                cyclomatic_complexity=complexity,
                runtime_coverage_pct=cov,
                reached_by_fuzzers=fuzzers,
            )
        )
    return stats


# ---------------------------------------------------------------------------
# Fuzz Introspector HTTP Client (stdlib urllib + injectable transport + disk cache)
# ---------------------------------------------------------------------------

IntrospectorTransport = Callable[[str, dict[str, str], float], bytes]


def _validate_http_url(url: str, name: str) -> str:
    cleaned = validate_non_empty_str(url, name, max_len=2048)
    parsed = urllib.parse.urlparse(cleaned)
    if parsed.scheme not in ("http", "https") or not parsed.netloc:
        raise ValidationError(f"{name} must be a valid http(s) URL, got {cleaned!r}")
    return cleaned


def _default_introspector_transport(url: str, headers: dict[str, str], timeout_s: float) -> bytes:
    safe_url = _validate_http_url(url, "url")
    safe_headers = {
        sanitize_header_value(k, "header_key"): sanitize_header_value(v, f"header[{k}]")
        for k, v in headers.items()
    }
    req = urllib.request.Request(safe_url, headers=safe_headers, method="GET")  # noqa: S310
    with urllib.request.urlopen(req, timeout=timeout_s) as resp:  # noqa: S310
        return resp.read()


class FuzzIntrospectorClient:
    """Fetches & caches OSS-Fuzz Fuzz Introspector JSON coverage summaries."""

    def __init__(
        self,
        *,
        base_url: str = "https://introspector.oss-fuzz.com/api",
        cache_dir: Path | str | None = None,
        cache_ttl_seconds: int = 3600,
        timeout_s: float = 20.0,
        transport: IntrospectorTransport | None = None,
    ) -> None:
        self._base_url = _validate_http_url(base_url, "base_url").rstrip("/")
        self._cache_dir = Path(cache_dir) if cache_dir is not None else None
        self._cache_ttl = validate_positive_int(
            cache_ttl_seconds, "cache_ttl_seconds", min_value=0, max_value=86_400 * 30
        )
        self._timeout_s = validate_finite_float(
            timeout_s, "timeout_s", min_value=0.1, max_value=120.0
        )
        self._transport = transport or _default_introspector_transport

    def _cache_file(self, project_name: str) -> Path | None:
        if self._cache_dir is None:
            return None
        safe_slug = _SAFE_IDENT_RE.sub("_", project_name).strip("_") or "project"
        return validate_safe_path(self._cache_dir, f"{safe_slug}_introspector.json")

    def fetch_raw_summary(
        self,
        project_name: str,
        *,
        url: str | None = None,
        force_refresh: bool = False,
    ) -> dict[str, Any]:
        """Fetch raw Fuzz Introspector summary dict, reading/writing local disk cache if set."""
        proj = validate_non_empty_str(project_name, "project_name", max_len=128)
        if not _PROJECT_SLUG_RE.match(proj):
            raise ValidationError(f"Invalid OSS-Fuzz project_name: {proj!r}")

        cache_path = self._cache_file(proj)
        if (
            cache_path is not None
            and not force_refresh
            and cache_path.exists()
            and self._cache_ttl > 0
        ):
            age_s = time.time() - cache_path.stat().st_mtime
            if age_s <= self._cache_ttl:
                cached = json.loads(cache_path.read_text(encoding="utf-8"))
                if isinstance(cached, dict):
                    return cached

        target_url = (
            _validate_http_url(url, "url")
            if url is not None
            else f"{self._base_url}/all-functions?project={urllib.parse.quote(proj)}"
        )
        headers = {
            "Accept": "application/json",
            "User-Agent": "diffguard-verify-fuzz-triage",
        }
        raw_bytes = self._transport(target_url, headers, self._timeout_s)
        parsed = json.loads(raw_bytes.decode("utf-8"))
        if not isinstance(parsed, dict):
            raise ValidationError(
                f"Fuzz Introspector payload must be a JSON object, got {type(parsed).__name__}"
            )

        if cache_path is not None:
            cache_path.parent.mkdir(parents=True, exist_ok=True)
            cache_path.write_text(
                json.dumps(parsed, sort_keys=True, allow_nan=False),
                encoding="utf-8",
                newline="\n",
            )
        return parsed

    def fetch_project_coverage(
        self,
        project_name: str,
        *,
        url: str | None = None,
        force_refresh: bool = False,
    ) -> list[CoverageStat]:
        """Fetch and normalize Fuzz Introspector per-function coverage for `project_name`."""
        raw = self.fetch_raw_summary(project_name, url=url, force_refresh=force_refresh)
        return parse_fuzz_introspector_summary(raw)


# ---------------------------------------------------------------------------
# String- and Comment-Aware Brace-Balanced Function Extractors (C / C++ / Rust)
# ---------------------------------------------------------------------------


def _mask_c_rust_strings_and_comments(source: str, language: SourceLanguage) -> str:
    """Mask strings, char literals, and comments in C/C++/Rust preserving exact 1:1 indices."""
    out: list[str] = []
    n = len(source)
    i = 0
    is_rust = language == SourceLanguage.RUST
    is_cpp = language == SourceLanguage.CPP

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        # Single-line comment // ...
        if ch == "/" and nxt == "/":
            out.append("  ")
            i += 2
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Block comment /* ... */ (nested in Rust)
        if ch == "/" and nxt == "*":
            out.append("  ")
            i += 2
            depth = 1
            while i < n and depth > 0:
                if is_rust and source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    out.append("  ")
                    i += 2
                    continue
                if source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                    continue
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
            continue

        # Rust raw string literal: r"...", r#"..."#, br"...", br#"..."#
        if is_rust and ch in ("r", "b"):
            prev_is_ident = i > 0 and (source[i - 1].isalnum() or source[i - 1] == "_")
            if not prev_is_ident:
                j = i + 1 if ch == "r" else (i + 2 if nxt == "r" else -1)
                if j != -1 and j < n:
                    hashes = 0
                    while j + hashes < n and source[j + hashes] == "#":
                        hashes += 1
                    if j + hashes < n and source[j + hashes] == '"':
                        # Emit prefix + opening delimiter masked as spaces/quote
                        prefix_len = (j + hashes + 1) - i
                        out.append(" " * (prefix_len - 1) + '"')
                        i = j + hashes + 1
                        closing = '"' + ("#" * hashes)
                        while i < n:
                            if source.startswith(closing, i):
                                out.append('"' + (" " * hashes))
                                i += len(closing)
                                break
                            out.append("\n" if source[i] == "\n" else " ")
                            i += 1
                        continue

        # C++ raw string literal: R"delim(...)delim"
        if is_cpp and ch == "R" and nxt == '"':
            prev_is_ident = i > 0 and (source[i - 1].isalnum() or source[i - 1] == "_")
            if not prev_is_ident:
                paren_pos = source.find("(", i + 2)
                if paren_pos != -1 and paren_pos - (i + 2) <= 16:
                    delim = source[i + 2 : paren_pos]
                    if "\n" not in delim and " " not in delim and ")" not in delim:
                        closing = f"){delim}\""
                        end_pos = source.find(closing, paren_pos + 1)
                        if end_pos != -1:
                            span = source[i : end_pos + len(closing)]
                            out.append("".join("\n" if c == "\n" else " " for c in span))
                            i = end_pos + len(closing)
                            continue

        # Double-quoted string literal "..."
        if ch == '"':
            out.append('"')
            i += 1
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if source[i + 1] == "\n" else " ")
                    i += 2
                    continue
                if c == '"':
                    out.append('"')
                    i += 1
                    break
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue

        # Character literal '...' (preserve Rust lifetimes like 'a / 'static!)
        if ch == "'":
            if is_rust:
                # Only treat as char literal if `'x'` or `'\...'`
                if (
                    i + 2 < n
                    and source[i + 1] != "\\"
                    and source[i + 1] != "\n"
                    and source[i + 2] == "'"
                ):
                    out.append("' '")
                    i += 3
                    continue
                if i + 2 < n and source[i + 1] == "\\":
                    end_q = source.find("'", i + 2)
                    nl = source.find("\n", i + 2)
                    if end_q != -1 and (nl == -1 or end_q < nl) and (end_q - i) <= 16:
                        out.append("'" + (" " * (end_q - i - 1)) + "'")
                        i = end_q + 1
                        continue
                out.append("'")
                i += 1
                continue
            else:
                out.append("'")
                i += 1
                while i < n and source[i] != "\n":
                    c = source[i]
                    if c == "\\" and i + 1 < n:
                        out.append("  ")
                        i += 2
                        continue
                    if c == "'":
                        out.append("'")
                        i += 1
                        break
                    out.append(" ")
                    i += 1
                continue

        out.append(ch)
        i += 1
    return "".join(out)


def _find_matching_delim(text: str, start_idx: int, open_ch: str, close_ch: str) -> int:
    """Return index of matching closing delimiter (handling `->`/`=>` when matching `< >`)."""
    depth = 0
    n = len(text)
    i = start_idx
    while i < n:
        ch = text[i]
        if open_ch == "<" and ch == ">" and i > 0 and text[i - 1] in ("-", "="):
            i += 1
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _extract_brace_body(
    masked_source: str, orig_source: str, open_brace_idx: int
) -> tuple[str, int]:
    """Return `(original_body_slice, close_brace_idx)` using masked brace matching."""
    close_idx = _find_matching_delim(masked_source, open_brace_idx, "{", "}")
    if close_idx == -1:
        return orig_source[open_brace_idx:], len(orig_source) - 1
    return orig_source[open_brace_idx : close_idx + 1], close_idx


def _skip_c_prefix_constructs(header: str) -> int:
    """Advance past `template<...>`, `__attribute__((...))`, `__declspec(...)`, `[[...]]`."""
    n = len(header)
    i = 0
    while i < n:
        while i < n and header[i].isspace():
            i += 1
        if i >= n:
            break
        # C++ attribute [[...]]
        if header.startswith("[[", i):
            end = header.find("]]", i + 2)
            if end != -1:
                i = end + 2
                continue
        # template<...>
        m_tpl = re.match(r"template\s*<", header[i:])
        if m_tpl:
            lt_pos = i + m_tpl.end() - 1
            gt_pos = _find_matching_delim(header, lt_pos, "<", ">")
            if gt_pos != -1:
                i = gt_pos + 1
                continue
        # __attribute__((...)) or __declspec(...)
        m_attr = re.match(r"(?:__attribute__|__declspec|alignas)\s*\(", header[i:])
        if m_attr:
            lp_pos = i + m_attr.end() - 1
            rp_pos = _find_matching_delim(header, lp_pos, "(", ")")
            if rp_pos != -1:
                i = rp_pos + 1
                continue
        break
    return i


def _find_c_header_start(masked: str, brace_idx: int) -> int:
    """Scan backward from `{` to the start of the enclosing declaration header."""
    start = 0
    idx = brace_idx - 1
    paren_depth = 0
    angle_depth = 0
    bracket_depth = 0
    while idx >= 0:
        ch = masked[idx]
        if ch == ")":
            paren_depth += 1
        elif ch == "(":
            paren_depth = max(0, paren_depth - 1)
        elif ch == "]":
            bracket_depth += 1
        elif ch == "[":
            bracket_depth = max(0, bracket_depth - 1)
        elif ch == ">" and (idx == 0 or masked[idx - 1] not in ("-", "=")):
            angle_depth += 1
        elif ch == "<":
            angle_depth = max(0, angle_depth - 1)
        elif paren_depth == 0 and bracket_depth == 0 and angle_depth == 0:
            if ch in (";", "{", "}"):
                start = idx + 1
                break
            # Access specifier label inside class/struct: `public:` / `private:` / `protected:`
            if ch == ":" and (idx == 0 or masked[idx - 1] != ":") and (
                idx + 1 >= len(masked) or masked[idx + 1] != ":"
            ):
                prefix_slice = masked[max(0, idx - 15) : idx].rstrip()
                if re.search(r"\b(?:public|private|protected)$", prefix_slice):
                    start = idx + 1
                    break
        idx -= 1

    # Drop any leading preprocessor `#...` lines inside [start, brace_idx)
    seg = masked[start:brace_idx]
    lines = seg.splitlines(keepends=True)
    offset = 0
    for ln in lines:
        stripped = ln.lstrip()
        if not stripped or stripped.startswith("#"):
            offset += len(ln)
            continue
        break
    return start + offset


def _parse_c_cpp_function_header(header_masked: str) -> str | None:
    """Return qualified C/C++ function name if `header_masked` is a valid function definition."""
    stripped = header_masked.strip()
    if not stripped:
        return None

    # Advance past leading template/attribute constructs and scan for the parameter `(`
    pos = _skip_c_prefix_constructs(stripped)
    n = len(stripped)
    param_open = -1
    i = pos
    while i < n:
        ch = stripped[i]
        # Skip inline __attribute__((...)) / __declspec(...) / [[...]] / template<...> / <...>
        if stripped.startswith("[[", i):
            end = stripped.find("]]", i + 2)
            if end != -1:
                i = end + 2
                continue
        m_attr = re.match(r"(?:__attribute__|__declspec|decltype|alignas)\s*\(", stripped[i:])
        if m_attr:
            lp = i + m_attr.end() - 1
            rp = _find_matching_delim(stripped, lp, "(", ")")
            if rp != -1:
                i = rp + 1
                continue
        if ch == "<":
            gt = _find_matching_delim(stripped, i, "<", ">")
            if gt != -1:
                i = gt + 1
                continue
        if ch == "=":
            # Assignment / initializer list (`int x[] = {1, 2}`) before parameter list
            return None
        if ch == "(":
            param_open = i
            break
        i += 1

    if param_open == -1:
        return None

    param_close = _find_matching_delim(stripped, param_open, "(", ")")
    if param_close == -1:
        return None

    # Validate tail between `)` and `{`: no `;` or bare `=` outside `noexcept(...)` / `[[...]]`
    tail = stripped[param_close + 1 :].strip()
    if ";" in tail:
        return None

    # Extract function name immediately preceding `(`
    before_paren = stripped[:param_open].rstrip()
    m_name = _C_QUALIFIED_NAME_RE.search(before_paren)
    if not m_name:
        return None
    raw_name = m_name.group(0)
    # Normalize spaces around `::`
    fn_name = re.sub(r"\s*::\s*", "::", raw_name)
    bare_name = fn_name.split("::")[-1].lstrip("~")
    if bare_name in _C_CONTROL_KEYWORDS:
        return None

    # Reject container/control prefixes before `fn_name`
    prefix_before_name = before_paren[: m_name.start()].strip()
    if not prefix_before_name and "::" not in fn_name and not raw_name.startswith("~"):
        # Bare call or macro `FOO(...) {` with no return type and not qualified
        return None
    if re.match(r"^(?:else|return|case|typedef|using)\b", prefix_before_name):
        return None
    if re.search(r"\b(?:namespace|enum|union)\s*$", prefix_before_name):
        return None

    return fn_name


def _extract_c_cpp_functions(
    orig_source: str, masked_source: str
) -> list[tuple[str, str, str]]:
    """Brace-balanced C/C++ function extractor handling pointers, macros, templates, & fn-ptrs."""
    extracted: list[tuple[str, str, str]] = []
    n = len(masked_source)
    i = 0
    while i < n:
        if masked_source[i] != "{":
            i += 1
            continue
        header_start = _find_c_header_start(masked_source, i)
        header_masked = masked_source[header_start:i]
        fn_name = _parse_c_cpp_function_header(header_masked)
        if fn_name is not None:
            body, close_idx = _extract_brace_body(masked_source, orig_source, i)
            sig = " ".join(orig_source[header_start:i].split())
            extracted.append((fn_name, sig, body))
            i = close_idx + 1
            continue
        # Otherwise (namespace/class/struct/extern "C"), step inside `{` to inspect members
        i += 1
    return extracted


def _extract_rust_functions(
    orig_source: str, masked_source: str
) -> list[tuple[str, str, str]]:
    """Brace-balanced Rust extractor for `extern \"C\" fn`, `const fn`, generics, and `where`."""
    extracted: list[tuple[str, str, str]] = []
    n = len(masked_source)
    pos = 0
    while pos < n:
        match = _RUST_FN_KW_RE.search(masked_source, pos)
        if not match:
            break
        fn_kw_start = match.start()
        fn_name = match.group("name")
        cur = match.end()

        # Skip optional nested generic parameters `<T: Iterator<Item = Vec<u8>>>`
        while cur < n and masked_source[cur].isspace():
            cur += 1
        if cur < n and masked_source[cur] == "<":
            gt = _find_matching_delim(masked_source, cur, "<", ">")
            if gt == -1:
                pos = match.end()
                continue
            cur = gt + 1

        # Parameter list `(...)`
        while cur < n and masked_source[cur].isspace():
            cur += 1
        if cur >= n or masked_source[cur] != "(":
            pos = match.end()
            continue
        rp = _find_matching_delim(masked_source, cur, "(", ")")
        if rp == -1:
            pos = match.end()
            continue
        cur = rp + 1

        # Scan return type + optional `where` clause until `{` or `;`
        brace_idx = -1
        while cur < n:
            ch = masked_source[cur]
            if ch == "<":
                gt = _find_matching_delim(masked_source, cur, "<", ">")
                cur = (gt + 1) if gt != -1 else (cur + 1)
                continue
            if ch == "(":
                end_p = _find_matching_delim(masked_source, cur, "(", ")")
                cur = (end_p + 1) if end_p != -1 else (cur + 1)
                continue
            if ch == "[":
                end_b = _find_matching_delim(masked_source, cur, "[", "]")
                cur = (end_b + 1) if end_b != -1 else (cur + 1)
                continue
            if ch == ";":
                # Trait method declaration / extern fn declaration without body
                break
            if ch == "{":
                brace_idx = cur
                break
            cur += 1

        if brace_idx == -1:
            pos = cur + 1
            continue

        # Walk backward from `fn` to include `pub(...)`, `const`, `async`, `unsafe`, `extern "C"`
        hdr_start = fn_kw_start
        scan = fn_kw_start - 1
        paren_depth = 0
        while scan >= 0:
            ch = masked_source[scan]
            if ch == ")":
                paren_depth += 1
            elif ch == "(":
                paren_depth = max(0, paren_depth - 1)
            elif paren_depth == 0 and ch in (";", "{", "}", "]"):
                hdr_start = scan + 1
                break
            scan -= 1
        else:
            hdr_start = 0

        body, close_idx = _extract_brace_body(masked_source, orig_source, brace_idx)
        sig = " ".join(orig_source[hdr_start:brace_idx].split())
        extracted.append((fn_name, sig, body))
        pos = close_idx + 1
    return extracted


def _extract_functions(source: str, language: SourceLanguage) -> list[tuple[str, str, str]]:
    """Extract `(fn_name, signature, body)` tuples from C/C++/Rust source or diff text."""
    # If input looks like a unified diff, keep added and context lines.
    if "\n@@ " in source or source.startswith(("--- ", "diff --git")):
        lines = []
        for ln in source.splitlines():
            if ln.startswith(("---", "+++", "@@", "diff --git", "index ")):
                continue
            if ln.startswith("+") or ln.startswith(" "):
                lines.append(ln[1:])
        effective = "\n".join(lines)
    else:
        effective = source

    masked = _mask_c_rust_strings_and_comments(effective, language)
    if language == SourceLanguage.RUST:
        return _extract_rust_functions(effective, masked)
    return _extract_c_cpp_functions(effective, masked)


def _score_function_body(
    fn_name: str,
    body: str,
    language: SourceLanguage,
) -> tuple[float, tuple[RiskSignal, ...]]:
    heuristics = _RUST_HEURISTICS if language == SourceLanguage.RUST else _C_HEURISTICS
    masked_body = _mask_c_rust_strings_and_comments(body, language)
    raw_lines = body.splitlines()
    masked_lines = masked_body.splitlines()
    while len(masked_lines) < len(raw_lines):
        masked_lines.append("")
    pairs = [
        (m.strip(), r.strip())
        for m, r in zip(masked_lines, raw_lines, strict=True)
        if m.strip()
    ]

    signals: list[RiskSignal] = []
    total_score = 0.0

    for category, weight, regex in heuristics:
        hits = [r for m, r in pairs if regex.search(m)]
        if hits:
            count = len(hits)
            # Diminishing returns per category via capped linear + sqrt-like saturation
            contrib = weight * (1.0 + 0.35 * min(count - 1, 6))
            total_score += contrib
            signals.append(
                RiskSignal(
                    category=category,
                    count=count,
                    weight=weight,
                    sample_line=hits[0][:240],
                )
            )

    # Recursive descent detection: direct self-call inside body (excluding opening brace line)
    inner_pairs = pairs[1:] if len(pairs) > 1 else pairs
    bare_name = fn_name.split("::")[-1].lstrip("~")
    rec_pat = re.compile(rf"\b(?:{re.escape(fn_name)}|{re.escape(bare_name)})\s*\(")
    rec_hits = [r for m, r in inner_pairs if rec_pat.search(m)]
    if rec_hits:
        weight = 2.8
        total_score += weight * (1.0 + 0.25 * min(len(rec_hits) - 1, 4))
        signals.append(
            RiskSignal(
                category="recursive_descent",
                count=len(rec_hits),
                weight=weight,
                sample_line=rec_hits[0][:240],
            )
        )

    # Bonus for parser-like names (parse/decode/deserialize/unpack/lex)
    if re.search(
        r"(?:parse|decode|deserialize|unpack|lex|tokenize|read_)", fn_name, re.IGNORECASE
    ):
        total_score += 1.25

    return round(total_score, 3), tuple(signals)


class PatchRewardsFuzzer:
    """Rank uncovered parser targets and generate local libFuzzer/ASan PR harnesses."""

    def rank_targets(
        self,
        *,
        source_code: str,
        file_path: str,
        language: SourceLanguage = SourceLanguage.C,
        coverage_stats: list[CoverageStat] | None = None,
    ) -> list[FuzzTargetCandidate]:
        """Extract parser entrypoints, score bug density, and rank with coverage stats."""
        code = validate_non_empty_str(
            source_code, "source_code", max_len=2_000_000, allow_newlines=True
        )
        fpath = validate_non_empty_str(file_path, "file_path", max_len=512)
        cov_by_name = {c.function_name: c for c in (coverage_stats or [])}

        candidates: list[FuzzTargetCandidate] = []
        for fn_name, sig, body in _extract_functions(code, language):
            bug_score, signals = _score_function_body(fn_name, body, language)
            stat = cov_by_name.get(fn_name) or cov_by_name.get(fn_name.split("::")[-1])
            cov_pct = stat.runtime_coverage_pct if stat else 0.0
            fuzzers = stat.reached_by_fuzzers if stat else 0
            complexity = (
                stat.cyclomatic_complexity
                if stat
                else max(1, body.count("if") + body.count("for") + body.count("while") + 1)
            )

            # Uncovered gap multiplier: 0% coverage -> 1.5x, 100% coverage -> 0.25x
            uncovered_mult = 0.25 + 1.25 * (1.0 - cov_pct / 100.0)
            zero_fuzzer_bonus = 1.35 if fuzzers == 0 else 1.0
            complexity_factor = 1.0 + min(complexity, 30) * 0.03
            priority = round(bug_score * uncovered_mult * zero_fuzzer_bonus * complexity_factor, 3)

            candidates.append(
                FuzzTargetCandidate(
                    function_name=fn_name,
                    file_path=stat.file_path if stat else fpath,
                    language=language,
                    signature=sig,
                    bug_density_score=bug_score,
                    priority_score=priority,
                    runtime_coverage_pct=cov_pct,
                    reached_by_fuzzers=fuzzers,
                    signals=signals,
                )
            )

        candidates.sort(
            key=lambda c: (-c.priority_score, -c.bug_density_score, c.function_name)
        )
        return candidates

    def generate_harness_bundle(
        self,
        candidate: FuzzTargetCandidate,
        *,
        header_include: str | None = None,
        target_library_flags: str = "",
        max_input_bytes: int = 65_536,
        fuzz_seconds: int = 300,
        output_dir: Path | str | None = None,
    ) -> FuzzHarnessBundle:
        """Generate libFuzzer / cargo-fuzz harness, commands, corpus plan, and PR checklist."""
        validate_positive_int(max_input_bytes, "max_input_bytes", max_value=16_777_216)
        validate_positive_int(fuzz_seconds, "fuzz_seconds", max_value=86_400)
        safe_fn = _SAFE_IDENT_RE.sub("_", candidate.function_name).strip("_") or "target"
        lib_flags = target_library_flags.strip()

        if candidate.language == SourceLanguage.RUST:
            harness_filename = f"fuzz/fuzz_targets/fuzz_{safe_fn}.rs"
            harness_source = (
                "#![no_main]\n\n"
                "use libfuzzer_sys::fuzz_target;\n\n"
                f"// Ranked target: `{candidate.function_name}` ({candidate.file_path})\n"
                f"// Bug-density={candidate.bug_density_score}, "
                f"priority={candidate.priority_score}\n"
                "fuzz_target!(|data: &[u8]| {\n"
                f"    if data.is_empty() || data.len() > {max_input_bytes} {{\n"
                "        return;\n"
                "    }\n"
                f"    // TODO: Wire crate import and invoke `{candidate.function_name}` cleanly:\n"
                f"    // let _ = target_crate::{candidate.function_name}(data);\n"
                "    let _ = data;\n"
                "});\n"
            )
            compile_cmd = (
                f'RUSTFLAGS="-Zsanitizer=address" cargo +nightly fuzz build fuzz_{safe_fn}'
            )
            run_cmd = (
                f"cargo +nightly fuzz run fuzz_{safe_fn} -- "
                f"-max_len={max_input_bytes} -max_total_time={fuzz_seconds}"
            )
        else:
            is_cpp = candidate.language == SourceLanguage.CPP
            ext = "cc" if is_cpp else "c"
            compiler = "clang++" if is_cpp else "clang"
            harness_filename = f"fuzz/fuzz_{safe_fn}.{ext}"
            inc = (
                validate_non_empty_str(header_include, "header_include", max_len=256)
                if header_include
                else Path(candidate.file_path).with_suffix(".h").name
            )
            extern_prefix = 'extern "C" ' if is_cpp else ""
            harness_source = (
                "/* Local libFuzzer harness template for OSS-Fuzz Defensive Triage hardening.\n"
                f" * Target function: {candidate.function_name} ({candidate.file_path})\n"
                f" * Signature: {candidate.signature}\n"
                f" * Bug-density score: {candidate.bug_density_score} | "
                f"Priority score: {candidate.priority_score}\n"
                " */\n"
                "#include <stddef.h>\n"
                "#include <stdint.h>\n"
                f'#include "{inc}"\n\n'
                f"{extern_prefix}int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {{\n"
                f"    if (data == NULL || size == 0 || size > {max_input_bytes}u) {{\n"
                "        return 0;\n"
                "    }\n"
                f"    /* TODO: Adapt argument mapping for `{candidate.function_name}` and free\n"
                "     * any returned heap buffers so LeakSanitizer stays clean. */\n"
                f"    /* (void){candidate.function_name}(data, size); */\n"
                "    (void)data;\n"
                "    (void)size;\n"
                "    return 0;\n"
                "}\n"
            )
            extra = f" {lib_flags}" if lib_flags else ""
            compile_cmd = (
                f"{compiler} -g -O1 -fsanitize=fuzzer,address,undefined "
                f"-fno-omit-frame-pointer {harness_filename} {candidate.file_path}"
                f"{extra} -o build/fuzz_{safe_fn}"
            )
            run_cmd = (
                f"./build/fuzz_{safe_fn} fuzz/corpus_{safe_fn}/ "
                f"-max_len={max_input_bytes} -max_total_time={fuzz_seconds} "
                "-jobs=4 -workers=4"
            )

        seed_corpus_plan = (
            "1. Minimal valid fixture (smallest spec-compliant input accepted by the parser).",
            "2. Boundary sizes: 0 bytes, 1 byte, 16 bytes, 4096 bytes, and max_input_bytes.",
            "3. Truncated header / premature EOF variants at every structural field boundary.",
            "4. Integer-overflow scalars: 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF.",
            "5. Deeply nested container/recursion inputs (depth 64, 256, 2048) for stack bounds.",
            "6. Grammar dictionary (`-dict=parser.dict`) with magic bytes, keywords, delimiters.",
        )

        pr_quality_checklist = (
            "Confirm project eligibility & current rules on OSS-Fuzz Defensive Triage / OSS-Fuzz.",
            "Include a minimal, deterministic unit regression test (no bloated binary blobs).",
            "Fix root cause cleanly (bounds checks, checked integer math, depth cap).",
            "Verify full upstream test suite + ASan + UBSan + MSan pass with zero warnings.",
            "Follow upstream coding style, commit convention, and CLA/DCO requirements.",
            "Human review complete: verify zero unintended API breakage before opening PR.",
        )

        written_path: Path | None = None
        if output_dir is not None:
            dest = validate_safe_path(output_dir, harness_filename)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(harness_source, encoding="utf-8", newline="\n")
            written_path = dest

        return FuzzHarnessBundle(
            target=candidate,
            harness_filename=harness_filename,
            harness_source=harness_source,
            compile_command=compile_cmd,
            run_command=run_cmd,
            seed_corpus_plan=seed_corpus_plan,
            pr_quality_checklist=pr_quality_checklist,
            written_path=written_path,
        )
