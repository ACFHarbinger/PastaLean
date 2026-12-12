"""Walrus, mutating `global`, and `with` must reach the IR — not degrade to pyUnsupported.

Run: `python tests/test_syntax_namedexpr_global.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import translate_to_json  # noqa: E402


def _ir(source: str) -> dict:
    return json.loads(translate_to_json(source, best_effort=False))


def _dump(source: str) -> str:
    return json.dumps(_ir(source))


def test_named_expr_is_in_the_ir():
    dumped = _dump("def f(n):\n    if (x := n) > 0:\n        return x\n    return 0\n")
    assert "NamedExpr" in dumped
    assert "pyUnsupported" not in dumped


def test_mutating_global_is_in_the_ir():
    dumped = _dump("g = 0\ndef bump():\n    global g\n    g += 1\n    return g\n")
    assert '"node_type": "Global"' in dumped or '"node_type":"Global"' in dumped.replace(" ", "")
    assert "pyUnsupported" not in dumped
    assert "g += 1" not in dumped  # source is gone; the AugAssign is IR


def test_with_is_in_the_ir():
    dumped = _dump(
        "class C:\n    def __enter__(self):\n        return 1\n"
        "    def __exit__(self, a, b, c):\n        return False\n"
        "def f():\n    with C() as x:\n        return x\n"
    )
    assert '"node_type": "With"' in dumped or '"node_type":"With"' in dumped.replace(" ", "")
    assert "pyUnsupported" not in dumped


def test_nonlocal_is_in_the_ir():
    dumped = _dump(
        "def outer():\n    n = 0\n    def inner():\n        nonlocal n\n        n += 1\n        return n\n"
        "    return inner()\n"
    )
    assert "Nonlocal" in dumped
    assert "pyUnsupported" not in dumped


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
