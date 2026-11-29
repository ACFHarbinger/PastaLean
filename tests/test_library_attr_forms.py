"""Attribute forms of library submodules (`np.linalg.det`, `numpy.linalg.det`, `la.det` after
`import numpy.linalg as la`, `sp.linalg.det`, `from numpy import linalg`) must translate to exactly
the Lean of the from-import form (`from numpy.linalg import det`), and the Lean must compile.
Programs live in `example_scripts/libraries_py/{numpy,scipy}_linalg_*.py`; `--mode run` keeps the
numpy shims (Float-only) type-correct.

Run with `uv run python tests/test_library_attr_forms.py` (or `pytest`).
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "example_scripts" / "libraries_py"
GROUPS = {"numpy": "numpy_linalg", "scipy": "scipy_linalg"}


def translate_all(mode: str) -> dict[str, str]:
    progs = sorted(p for g in GROUPS.values() for p in EXAMPLES.glob(f"{g}_*.py"))
    with tempfile.TemporaryDirectory() as tmp:
        summary = Path(tmp) / "summary.json"
        subprocess.run(
            ["uv", "run", "pastalean", "batch", "--check", "--strict", "--emit-lean", "--quiet",
             "--mode", mode, "--timeout", "900", "--summary", str(summary), *map(str, progs)],
            cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True)
        records = json.loads(summary.read_text())["files"]
    bad = [r["file"] for r in records if r["status"] != "ok"]
    assert not bad, f"did not translate and compile cleanly: {bad}"
    return {Path(r["file"]).name: r["lean"] for r in records}


def test_attribute_forms_match_from_import(mode: str = "run") -> None:
    leans = translate_all(mode)
    for group, prefix in GROUPS.items():
        reference = leans[f"{prefix}_from_import.py"]
        assert "pyUnsupported" not in reference
        forms = [n for n in leans if n.startswith(f"{prefix}_attr")]
        assert forms, group
        for name in forms:
            assert leans[name] == reference, f"{name} differs from the from-import form"


if __name__ == "__main__":
    for mode in ("run", "prove"):
        test_attribute_forms_match_from_import(mode)
        print(f"ok   attribute forms match from-import ({mode})")
