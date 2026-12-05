"""Regressions for fork issues #1, #2 and #4, plus the real-map sync check.

Translation cases boot the Lean backend (`pastalean translate`). The reporting and
sync checks are pure Python.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.main import _ok_compile_line, _sorry_count  # noqa: E402
from pastalean.refute import classify  # noqa: E402
from pastalean.transpile.driver import REAL_TRANSCENDENTAL_MEMBERS, _splice_taste_winners  # noqa: E402

FIXTURES = ROOT / "tests" / "fixtures"

_REAL_FNS = {
    "math": ("Libraries/math/Mapping.lean", "pythonMathMemberMapReal?"),
    "numpy": ("Libraries/numpy/Mapping.lean", "pythonNumpyMemberMapReal?"),
    "scipy": ("Libraries/scipy/Mapping.lean", "pythonScipyMemberMapReal?"),
}


def _lean_real_members(rel: str, fn: str) -> set[str]:
    text = (ROOT / rel).read_text(encoding="utf-8")
    m = re.search(rf"def {re.escape(fn)}.*?match member with\n(.*?)  \| _ => none", text, re.S)
    assert m, f"{fn} not found in {rel}"
    return set(re.findall(r'\| "([^"]+)" =>', m.group(1)))


def test_real_transcendental_members_match_lean_maps():
    for module, (rel, fn) in _REAL_FNS.items():
        assert REAL_TRANSCENDENTAL_MEMBERS[module] == _lean_real_members(rel, fn), module
    assert set(REAL_TRANSCENDENTAL_MEMBERS) == set(_REAL_FNS)


def test_classify_keeps_lean_float_witness_when_cpython_is_down():
    assert classify("holds", "violates", "unavailable") == "FLOAT_ONLY"
    assert classify("unknown", "violates", "unavailable") == "FLOAT_ONLY"
    assert classify("unavailable", "violates", "unavailable") == "FLOAT_ONLY"
    assert classify("violates", "violates", "unavailable") == "REFUTED"
    assert classify("holds", "holds", "unavailable") is None


def test_ok_line_flags_remaining_sorry():
    assert _sorry_count("by sorry") == 1
    assert _sorry_count("all_goals sorry\n  sorry") == 2
    assert _ok_compile_line("sq.py", "theorem t := by sorry", flag_sorry=True) == (
        "ok: sq.py compiles, with 1 `sorry` remaining — contracts were not fully proved"
    )
    assert _ok_compile_line("sq.py", "theorem t := by sorry", flag_sorry=False) == "ok: sq.py compiles"
    assert _ok_compile_line("sq.py", "theorem t := by omega", flag_sorry=True) == "ok: sq.py compiles"


def _translate(path: Path, *extra: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["uv", "run", "pastalean", "translate", str(path), *extra],
        cwd=ROOT, capture_output=True, text=True, stdin=subprocess.DEVNULL,
    )


def test_rn_twin_with_contracts_is_computable():
    proc = _translate(FIXTURES / "sq_sqrt.py", "--no-check", "--mode", "both")
    assert proc.returncode == 0, proc.stderr
    assert "noncomputable def sq'rn" not in proc.stdout
    assert re.search(r"(?m)^def sq'rn\b", proc.stdout), proc.stdout


def test_matrix_ensures_compares_list_list_rat_and_real():
    proc = _translate(FIXTURES / "wrap_matrix.py", "--check", "--timeout", "180")
    assert proc.returncode == 0, proc.stderr
    assert "List (List ℝ)" not in proc.stderr or "Type mismatch" not in proc.stderr
    assert "Type mismatch" not in proc.stderr


def test_splice_drops_noop_all_goals_sorry():
    code = "by\n  taste?\n  all_goals sorry\n"
    off = len(code[: code.index("taste?")].encode())
    closed = _splice_taste_winners(code, [{"pos": off, "proof": "simp_all <;> omega"}])
    assert "sorry" not in closed, closed
    assert "simp_all <;> omega" in closed
    partial = _splice_taste_winners(code, [{"pos": off, "proof": "omega; sorry"}])
    assert "all_goals sorry" in partial, partial
    empty = _splice_taste_winners(code, [{"pos": off, "proof": ""}])
    assert "sorry" not in empty, empty
    assert "taste?" not in empty


def test_nested_loop_invariant_binder():
    proc = _translate(FIXTURES / "matmul3.py", "--no-check")
    assert proc.returncode == 0, proc.stderr
    code = proc.stdout
    assert "⇓⟨cur, out⟩" in code, code
    assert "⇓⟨cur, row⟩" in code, code
    assert "⇓⟨cur, s⟩" in code, code
    bullets = [line for line in code.splitlines() if line.strip().startswith("·")]
    assert len(bullets) >= 3, code


def test_scalar_contracts_prove_without_sorry():
    proc = _translate(
        ROOT / "example_scripts" / "mvcgen_playground" / "scalar_contracts.py",
        "--prove-asserts", "--no-check", "--mode", "prove", "--timeout", "180",
    )
    assert proc.returncode == 0, proc.stderr
    code = proc.stdout
    assert "sorry" not in code, code
    assert "taste?" not in code, code
    assert "theorem sq_correct : ∀ (x : Real)" in code or "theorem sq_correct : ∀ (x : ℝ)" in code, code


def test_nested_loop_prove_asserts_has_no_sorry():
    proc = _translate(FIXTURES / "matmul3.py", "--prove-asserts", "--check", "--timeout", "180")
    assert proc.returncode == 0, proc.stderr
    code = proc.stdout
    assert "sorry" not in code, code
    assert "taste?" not in code, code
    assert "⇓⟨cur, out⟩" in code and "⇓⟨cur, row⟩" in code and "⇓⟨cur, s⟩" in code, code
    assert "ok:" in proc.stderr and "sorry" not in proc.stderr, proc.stderr
