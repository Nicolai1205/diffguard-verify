"""Comprehensive unit, mutant-detection, CLI, and live 505-challenge tests for spec_skeptic."""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from diffguard_verify.cli import main as cli_main
from diffguard_verify.spec_skeptic import (
    NanodaState,
    audit_lean_repo,
    audit_proof_file,
    lex_lean4,
    parse_lean4_source,
    render_markdown_report,
    scan_proof_soundness,
)
from diffguard_verify.validators import ValidationError

_LIVE_CORPUS_ENV = os.environ.get("DIFFGUARD_OPENAI_MATH_LEAN", "").strip()
LIVE_OPENAI_MATH_LEAN: Path | None = Path(_LIVE_CORPUS_ENV) if _LIVE_CORPUS_ENV else None


# ---------------------------------------------------------------------------
# 1. Lean 4.34 State-Machine Lexer Torture Tests
# ---------------------------------------------------------------------------


def test_lexer_nested_comments_strings_chars_and_guillemets() -> None:
    """Nested `/- /- -/ -/`, `--`, strings, chars, primes, and `«...»` never false-flag."""
    src = """
/- def fake_outer
  /- still comment
     axiom fake_inner : False
     Lean.ofReduceBool
  -/
  def fake2 : Nat := 0
  partial def fake_partial : Nat := 0
-/
-- axiom line_comment_axiom : False
/-- Docstring mentioning opaque, partial, native_decide, sorry, and syntax. -/
def real_str : String := "def in string; axiom in string; sorry; native_decide"
def real_raw : String := r#"unsafe def raw_fake := 1; Lean.trustCompiler"#
def real_char_q : Char := '\\''
def real_char_a : Char := 'a'
def f' (x' : Nat) : Nat := x' + 1
def «def» : Nat := 42
def «my custom helper» : Nat := «def»
"""
    tokens, code_loc, comment_depth = lex_lean4(src)
    assert comment_depth == 0
    assert code_loc == 7  # 7 real `def` lines
    assert len(tokens) > 0

    analysis = parse_lean4_source(src, file_label="lexer_torture.lean")
    decl_names = [d.name for d in analysis.declarations]
    assert decl_names == [
        "real_str",
        "real_raw",
        "real_char_q",
        "real_char_a",
        "f'",
        "«def»",
        "«my custom helper»",
    ]
    assert analysis.proof_soundness_findings == ()
    assert analysis.spec_findings == ()


def test_lexer_unclosed_comment_and_invalid_types() -> None:
    """Unclosed block comment terminates cleanly; non-str raises ValidationError."""
    _, code_loc, depth = lex_lean4("def ok : Nat := 1\n/- unclosed /- nested -/")
    assert code_loc == 1
    assert depth == 1

    with pytest.raises(ValidationError):
        lex_lean4(None)  # type: ignore[arg-type]


# ---------------------------------------------------------------------------
# 2. Lean 4.34 Syntax Constructs: module, public import, @[expose], attribute in, mutual
# ---------------------------------------------------------------------------


def test_parser_lean434_module_public_import_expose_attr_in_and_mutual() -> None:
    """Handles Lean 4.34 module headers, public imports, attribute..in, and mutual blocks."""
    src = """
module

public import Mathlib.Algebra.Ring.Basic
public meta import Std.Data.HashMap
import all ComparatorChallenges.Helper

namespace Demo.Sub

@[expose]
structure SpecObj where
  «over» : Nat
  val : Nat

attribute [-instance] CategoryTheory.catToReflQuiver in
local instance customInst : Inhabited SpecObj := ⟨⟨0, 0⟩⟩

scoped instance scopedInst : Nonempty SpecObj := ⟨⟨0, 0⟩⟩

set_option backward.isDefEq.respectTransparency false in
abbrev MyAlias := SpecObj

mutual
  def evenSpec : Nat → Bool
    | 0 => true
    | n + 1 => oddSpec n

  def oddSpec : Nat → Bool
    | 0 => false
    | n + 1 => evenSpec n
end

local macro:max "𝕊" n:term : term => `(SpecObj.mk $n 0)
notation "⟦" x "⟧" => x
syntax "custom_kw" term : term

theorem target_thm : True := by
  sorry

end Demo.Sub
"""
    analysis = parse_lean4_source(src, file_label="lean434.lean")
    assert analysis.has_module_header is True
    assert [(i.module, i.is_public, i.is_meta, i.is_all) for i in analysis.imports] == [
        ("Mathlib.Algebra.Ring.Basic", True, False, False),
        ("Std.Data.HashMap", True, True, False),
        ("ComparatorChallenges.Helper", False, False, True),
    ]

    decls_by_name = {d.name: d for d in analysis.declarations}
    assert "SpecObj" in decls_by_name
    assert "expose" in decls_by_name["SpecObj"].attributes
    assert decls_by_name["SpecObj"].qualified_name == "Demo.Sub.SpecObj"

    assert "customInst" in decls_by_name
    assert "local" in decls_by_name["customInst"].modifiers
    assert "scopedInst" in decls_by_name
    assert "scoped" in decls_by_name["scopedInst"].modifiers

    assert "MyAlias" in decls_by_name
    assert decls_by_name["evenSpec"].in_mutual is True
    assert decls_by_name["oddSpec"].in_mutual is True
    assert decls_by_name["target_thm"].has_sorry is True

    finding_cats = {f.category for f in analysis.spec_findings}
    assert "ATTRIBUTE_INSTANCE_MUTATION" in finding_cats
    assert "LOCAL_INSTANCE" in finding_cats
    assert "SCOPED_INSTANCE" in finding_cats
    assert "SET_OPTION" in finding_cats
    assert "CUSTOM_MACRO" in finding_cats
    assert "CUSTOM_NOTATION" in finding_cats
    assert "CUSTOM_SYNTAX" in finding_cats


# ---------------------------------------------------------------------------
# 3. 100% Synthetic Soundness & TCB Mutant Detection Gate
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("mutant_code", "expected_proof_cat"),
    [
        ("theorem p : False := by sorry", "PROOF_SORRY"),
        ("theorem p : False := by admit", "PROOF_ADMIT"),
        ("theorem p : False := sorryAx False false", "PROOF_SORRY_AX"),
        ("theorem p : False := «sorryAx» False false", "PROOF_SORRY_AX"),
        ("theorem p : False := _root_.sorryAx False false", "PROOF_SORRY_AX"),
        ("axiom cheat : False", "AXIOM_DECL"),
        ("theorem p : 1 = 1 := by native_decide", "NATIVE_DECIDE"),
        ("theorem p : True := Lean.ofReduceBool", "LEAN_OF_REDUCE_BOOL"),
        ("theorem p : True := Lean.«ofReduceBool»", "LEAN_OF_REDUCE_BOOL"),
        ("theorem p : True := _root_.Lean.ofReduceBool", "LEAN_OF_REDUCE_BOOL"),
        ("theorem p : True := Lean.trustCompiler", "LEAN_TRUST_COMPILER"),
        ("theorem p : True := Lean.«trustCompiler»", "LEAN_TRUST_COMPILER"),
        ("@[implemented_by evilFn] def goodFn : Nat := 0", "IMPLEMENTED_BY_ATTR"),
        ("@[Lean.implemented_by evilFn] def goodFn : Nat := 0", "IMPLEMENTED_BY_ATTR"),
        ("attribute [implemented_by evilFn] goodFn", "IMPLEMENTED_BY_ATTR"),
        ('@[extern "c_evil"] opaque cFn : Nat → Nat', "EXTERN_ATTR"),
        ('@[Lean.extern "c_evil"] opaque cFn : Nat → Nat', "EXTERN_ATTR"),
        ('attribute [extern "c_evil"] cFn', "EXTERN_ATTR"),
        ("unsafe def escapeHatch : Nat := 0", "UNSAFE_CODE"),
    ],
)
def test_proof_soundness_catches_100pct_of_mutants(
    mutant_code: str, expected_proof_cat: str
) -> None:
    findings = scan_proof_soundness(mutant_code, file_label="mutant.lean")
    cats = {f.category for f in findings}
    assert expected_proof_cat in cats, f"Missed {expected_proof_cat} in {mutant_code!r}: {findings}"


def test_spec_tcb_catches_partial_opaque_and_implemented_by_mutants() -> None:
    src = """
opaque secretConst : Nat
partial def nonTerminating (n : Nat) : Nat := nonTerminating (n + 1)
unsafe def unsafeHelper : Nat := 0
@[implemented_by unsafeHelper] def maskedHelper : Nat := 1
"""
    analysis = parse_lean4_source(src, file_label="spec_mutant.lean")
    cats = {f.category for f in analysis.spec_findings}
    assert {"SPEC_OPAQUE", "SPEC_PARTIAL", "SPEC_UNSAFE", "IMPLEMENTED_BY_ATTR"}.issubset(cats)


# ---------------------------------------------------------------------------
# 4. Synthetic Mini-Repo: Tri-State Nanoda, Transitive Closure, CLI & Report Gate
# ---------------------------------------------------------------------------


def test_synthetic_repo_closure_tristate_nanoda_and_cli(tmp_path: Path) -> None:
    repo = tmp_path / "mini_repo"
    lean_dir = repo / "lean"
    cc_dir = lean_dir / "ComparatorChallenges"
    hodge_dir = cc_dir / "HodgeConjectureCMAbelianVarieties"
    oai_dir = lean_dir / "OAI" / "Sub"
    (repo / ".git").mkdir(parents=True)
    lean_dir.mkdir(parents=True)
    (repo / ".git" / "HEAD").write_text("deadbeef" * 5 + "\n", encoding="utf-8", newline="\n")
    (lean_dir / "lean-toolchain").write_text(
        "leanprover/lean4:v4.34.1\n", encoding="utf-8", newline="\n"
    )
    (repo / "LICENSE").write_text(
        "Apache License\nVersion 2.0, January 2004\n", encoding="utf-8", newline="\n"
    )
    (lean_dir / "formalization.yaml").write_text(
        'version: "v0.4"\nautomation:\n  methods:\n    - method: agent\n\n'
        "review:\n  status: unchecked\n",
        encoding="utf-8",
        newline="\n",
    )
    (lean_dir / "lakefile.lean").write_text(
        'lean_lib HodgeConjecture where\n'
        '  srcDir := "ComparatorChallenges/HodgeConjectureCMAbelianVarieties"\n',
        encoding="utf-8",
        newline="\n",
    )

    # Challenge 1: enable_nanoda=true, imports OAI.Sub.Helper (clean stub sorry on target only)
    oai_dir.mkdir(parents=True)
    (oai_dir / "Helper.lean").write_text(
        "import Mathlib.Data.Nat.Basic\ndef helperVal : Nat := 7\n",
        encoding="utf-8",
        newline="\n",
    )
    (oai_dir / "Sol1.lean").write_text(
        "import OAI.Sub.Helper\ntheorem thm1 : helperVal = 7 := by native_decide\n",
        encoding="utf-8",
        newline="\n",
    )
    cc_dir.mkdir(parents=True)
    (cc_dir / "C1.lean").write_text(
        "import OAI.Sub.Helper\ntheorem thm1 : helperVal = 7 := by\n  sorry\n",
        encoding="utf-8",
        newline="\n",
    )
    (cc_dir / "C1.json").write_text(
        json.dumps(
            {
                "challenge_module": "ComparatorChallenges.C1",
                "solution_module": "OAI.Sub.Sol1",
                "theorem_names": ["thm1"],
                "definition_names": [],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "enable_nanoda": True,
            }
        ),
        encoding="utf-8",
        newline="\n",
    )

    # Challenge 2: enable_nanoda OMITTED, nested HodgeConjecture import + NOTICE
    (hodge_dir / "HodgeConjecture").mkdir(parents=True)
    (hodge_dir / "NOTICE").write_text(
        "HodgeConjecture\nCopyright 2026 The Formal Conjectures Authors\n",
        encoding="utf-8",
        newline="\n",
    )
    (hodge_dir / "HodgeConjecture" / "Core.lean").write_text(
        "structure HodgeObj where\n  dim : Nat\n", encoding="utf-8", newline="\n"
    )
    (hodge_dir / "Challenge.lean").write_text(
        "import HodgeConjecture.Core\ntheorem hodge_main : True := by sorry\n",
        encoding="utf-8",
        newline="\n",
    )
    hodge_mod = "ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Challenge"
    (hodge_dir / "main.json").write_text(
        json.dumps(
            {
                "challenge_module": hodge_mod,
                "solution_module": "OAI.Sub.Missing",
                "theorem_names": ["hodge_main"],
                "permitted_axioms": ["propext"],
            }
        ),
        encoding="utf-8",
        newline="\n",
    )

    # Challenge 3: enable_nanoda=false, unexpected sorry inside helper def
    (cc_dir / "C3.lean").write_text(
        "def brokenHelper : Nat := sorry\ntheorem thm3 : True := by sorry\n",
        encoding="utf-8",
        newline="\n",
    )
    (cc_dir / "C3.json").write_text(
        json.dumps(
            {
                "challenge_module": "ComparatorChallenges.C3",
                "solution_module": "",
                "theorem_names": ["thm3"],
                "enable_nanoda": False,
            }
        ),
        encoding="utf-8",
        newline="\n",
    )

    atlas = audit_lean_repo(lean_dir, scan_solutions=True)
    assert atlas.summary["total_challenges"] == 3
    assert atlas.summary["enable_nanoda_counts"] == {"true": 1, "false": 1, "omitted": 1}

    by_id = {c.challenge_id: c for c in atlas.challenges}
    assert by_id["C1"].enable_nanoda == NanodaState.TRUE
    assert by_id["C1"].spec_files_count == 2
    assert by_id["C1"].oai_imports == ("OAI.Sub.Helper",)
    assert by_id["C1"].expected_stub_sorry_count == 1
    assert by_id["C1"].unexpected_spec_sorry_count == 0
    assert any(f.category == "NATIVE_DECIDE" for f in by_id["C1"].proof_soundness_findings)

    hodge_rec = by_id["HodgeConjectureCMAbelianVarieties/main"]
    assert hodge_rec.enable_nanoda == NanodaState.OMITTED
    assert hodge_rec.spec_files_count == 2
    assert hodge_rec.hodge_imports == ("HodgeConjecture.Core",)

    assert by_id["C3"].enable_nanoda == NanodaState.FALSE
    assert by_id["C3"].unexpected_spec_sorry_count == 1
    assert any(f.category == "UNEXPECTED_SPEC_SORRY" for f in by_id["C3"].spec_findings)

    md = render_markdown_report(atlas)
    assert "Apache-2.0" in md
    assert "Section 6 of the Apache License" in md
    assert "The Formal Conjectures Authors" in md
    assert "status: unchecked" in md
    assert "method: agent" in md
    assert "deadbeef" * 5 in md

    # CLI test: full repo + single proof-file mode
    out_json = tmp_path / "out" / "atlas.json"
    out_md = tmp_path / "out" / "report.md"
    rc = cli_main(
        ["spec-skeptic", str(lean_dir), "--out-json", str(out_json), "--out-md", str(out_md)]
    )
    assert rc == 0
    assert out_json.is_file() and out_md.is_file()
    loaded = json.loads(out_json.read_text(encoding="utf-8"))
    assert loaded["summary"]["total_challenges"] == 3

    rc_bad = cli_main(
        ["spec-skeptic", str(lean_dir), "--proof-file", str(oai_dir / "Sol1.lean")]
    )
    assert rc_bad == 2
    rc_ok = cli_main(
        ["spec-skeptic", str(lean_dir), "--proof-file", str(oai_dir / "Helper.lean")]
    )
    assert rc_ok == 0
    # `--proof-file` also works without positional repo_lean_dir
    assert cli_main(["spec-skeptic", "--proof-file", str(oai_dir / "Sol1.lean")]) == 2
    assert cli_main(["spec-skeptic", "--proof-file", str(oai_dir / "Helper.lean")]) == 0
    assert audit_proof_file(oai_dir / "Helper.lean") == ()


def test_top_level_example_sorry_and_boundary_validation(tmp_path: Path) -> None:
    """Top-level `example` sorry is flagged; traversal imports & malformed JSON rejected."""
    lean_dir = tmp_path / "lean"
    cc_dir = lean_dir / "ComparatorChallenges"
    cc_dir.mkdir(parents=True)
    # Secret file outside lean_dir that a crafted `..` import must never resolve
    (tmp_path / "outside.lean").write_text("axiom leaked : False\n", encoding="utf-8", newline="\n")
    (cc_dir / "Edge.lean").write_text(
        "import «..».outside\n"
        "theorem target_thm : True := by\n"
        "  sorry\n\n"
        "example : False := by\n"
        "  sorry\n",
        encoding="utf-8",
        newline="\n",
    )
    (cc_dir / "Edge.json").write_text(
        json.dumps(
            {
                "challenge_module": "ComparatorChallenges.Edge",
                "theorem_names": ["target_thm"],
            }
        ),
        encoding="utf-8",
        newline="\n",
    )

    atlas = audit_lean_repo(lean_dir)
    rec = atlas.challenges[0]
    assert rec.spec_files_count == 1
    assert rec.expected_stub_sorry_count == 1
    assert rec.unexpected_spec_sorry_count == 1
    assert any(f.category == "UNEXPECTED_SPEC_SORRY" for f in rec.spec_findings)
    assert not any(f.category == "SPEC_AXIOM" for f in rec.spec_findings)

    # Boundary checks: top_n validation, bad CLI args, non-list theorem_names, invalid types
    with pytest.raises(ValidationError):
        render_markdown_report(atlas, top_n=0)
    with pytest.raises(ValidationError):
        render_markdown_report(atlas, top_n=True)  # type: ignore[arg-type]
    with pytest.raises(ValidationError):
        audit_lean_repo(123)  # type: ignore[arg-type]
    with pytest.raises(ValidationError):
        audit_proof_file(None)  # type: ignore[arg-type]
    with pytest.raises(SystemExit):
        cli_main(["spec-skeptic"])
    with pytest.raises(SystemExit):
        cli_main(["spec-skeptic", str(lean_dir), "--top", "0"])

    (cc_dir / "Bad.json").write_text(
        json.dumps(
            {
                "challenge_module": "ComparatorChallenges.Edge",
                "theorem_names": "not_a_list",
            }
        ),
        encoding="utf-8",
        newline="\n",
    )
    with pytest.raises(ValidationError):
        audit_lean_repo(lean_dir)


# ---------------------------------------------------------------------------
# 5. Live 505-Challenge Read-Only Corpus Gate
# ---------------------------------------------------------------------------


@pytest.mark.skipif(
    LIVE_OPENAI_MATH_LEAN is None or not LIVE_OPENAI_MATH_LEAN.is_dir(),
    reason="Set DIFFGUARD_OPENAI_MATH_LEAN to run the live 505-challenge corpus gate",
)
def test_live_505_challenge_read_only_audit_and_report_gate() -> None:
    """Verify exact 505-challenge count, tri-state nanoda, Hodge >200 files, OAI imports, & MD."""
    assert LIVE_OPENAI_MATH_LEAN is not None
    atlas = audit_lean_repo(LIVE_OPENAI_MATH_LEAN, scan_solutions=False)
    s = atlas.summary

    assert s["total_challenges"] == 505
    assert s["enable_nanoda_counts"] == {"true": 27, "false": 468, "omitted": 10}
    assert set(s["challenges_with_oai_imports"]) == {
        "CartierChartCompactnessSupport",
        "CharacterVarietiesAllSeamsSupport",
    }

    by_id = {c.challenge_id: c for c in atlas.challenges}
    hodge = by_id["HodgeConjectureCMAbelianVarieties/main"]
    assert hodge.spec_files_count > 200
    assert len(hodge.hodge_imports) > 200

    # Verify Apache-2.0, NOTICE, pinned SHA, and verbatim formalization.yaml gate
    md = render_markdown_report(atlas)
    assert "Apache-2.0" in md
    assert "Apache License, Version 2.0" in md
    assert "Section 6 of the Apache License" in md
    assert "HodgeConjectureCMAbelianVarieties/NOTICE" in md
    assert "The Formal Conjectures Authors" in md
    assert "review:\n  status: unchecked" in md
    assert "method: agent" in md
    assert len(atlas.attribution.upstream_commit_sha) == 40
    assert atlas.attribution.upstream_commit_sha in md
