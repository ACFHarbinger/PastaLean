"""Regressions for docs/syntax-gaps.md section A items that now compile.

Run: `python tests/test_syntax_gaps_a.py` (no pytest). Translation cases need
`uv run pastalean translate --no-check` (Lean backend).
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import (  # noqa: E402
    _USER_NAMESPACE,
    _crossfile_import_lines,
    _lean_module_path,
)

EXAMPLES = ROOT / "example_scripts"


def test_user_namespace_is_shared_root():
    assert _USER_NAMESPACE == "PastaLean.User.Root"


def test_crossfile_import_capitalizes_module_path():
    assert _lean_module_path("mathlib_module") == "Mathlib_module"
    body = [
        {
            "node_type": "ImportFrom",
            "module": "mathlib_module",
            "names": [{"name": "normalize"}, {"name": "det"}],
        }
    ]
    lines = _crossfile_import_lines(body)
    assert "import Mathlib_module" in lines


def test_driver_wraps_libraries_without_main():
    src = (ROOT / "src" / "transpile" / "driver.py").read_text(encoding="utf-8")
    assert 'namespace PastaLean.User.Root' in src
    assert "including in libraries with no `main`" in src
    assert "namespace «_PyProgram»" not in src


def _translate(path: Path, *extra: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["uv", "run", "pastalean", "translate", str(path), "--no-check", *extra],
        cwd=ROOT, capture_output=True, text=True, stdin=subprocess.DEVNULL,
    )


def test_zip_float_sum_ascribes_mode_correct_pair():
    proc = _translate(EXAMPLES / "commands" / "zip_float_sum.py")
    assert proc.returncode == 0, proc.stderr or proc.stdout
    out = proc.stdout
    assert "pyZip" in out
    # Prove twin: pair is `Rat × Rat` over `List Rat`. Run twin: `Float × Float` over `List Float`.
    assert ": Rat × Rat" in out or ": ℚ × ℚ" in out
    assert ": Float × Float" in out
    assert "namespace PastaLean.User.Root" in out


def test_dunder_float_add_honours_declared_types():
    proc = _translate(EXAMPLES / "commands" / "dunder_float_add.py")
    assert proc.returncode == 0, proc.stderr
    out = proc.stdout
    assert "instance : PastaLean.PyHAdd Offset Offset Offset" not in out
    assert "instance : PastaLean.PyHAdd Offset'rn Offset'rn Offset'rn" not in out
    # Arg and result are the declared `float`, not the class.
    assert (
        "instance : PastaLean.PyHAdd Offset Float Float" in out
        or "instance : PastaLean.PyHAdd Offset ℚ ℚ" in out
        or "instance : PastaLean.PyHAdd Offset Rat Rat" in out
    )


def test_mathlib_names_without_main_live_in_user_root():
    proc = _translate(EXAMPLES / "commands" / "mathlib_names_nolib.py")
    assert proc.returncode == 0, proc.stderr
    out = proc.stdout
    assert "namespace PastaLean.User.Root" in out
    assert "end PastaLean.User.Root" in out
    assert "def normalize" in out
    assert "def det" in out


def test_importer_inlines_local_module_inside_user_root():
    """CLI default inlines a sibling `.py` under mangled names; both still live in Root."""
    proc = _translate(EXAMPLES / "imports" / "importer.py")
    assert proc.returncode == 0, proc.stderr or proc.stdout
    out = proc.stdout
    assert "namespace PastaLean.User.Root" in out
    assert "m_mathlib_module_normalize" in out
    assert "m_mathlib_module_det" in out


def test_repo_level_imports_keep_lean_import_and_shared_root():
    """`resolve_imports=False` leaves `from mathlib_module import …` as a Lean `import`."""
    import json
    from pastalean.transpile.driver import translate_to_json

    src = (EXAMPLES / "imports" / "importer.py").read_text(encoding="utf-8")
    ir = json.loads(translate_to_json(
        src, filepath=str(EXAMPLES / "imports" / "importer.py"), resolve_imports=False,
    ))
    lines = _crossfile_import_lines(ir.get("body") or [])
    assert "import Mathlib_module" in lines


def main() -> int:
    failures = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"ok   {name}")
            except AssertionError as e:
                failures += 1
                print(f"FAIL {name}: {e}")
            except Exception as e:
                failures += 1
                print(f"FAIL {name}: {type(e).__name__}: {e}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
