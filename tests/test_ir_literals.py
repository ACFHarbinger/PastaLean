"""Complex and bytes literals must not abort translation of the whole file.

Run: `python tests/test_ir_literals.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import translate_to_json  # noqa: E402


def _loads(source: str, *, best_effort: bool) -> dict:
    return json.loads(translate_to_json(source, best_effort=best_effort))


def test_best_effort_keeps_the_rest_of_the_file():
    for literal in ("z = 2j", "z = 1 + 2j", "b = b'hi'"):
        ir = _loads(f"{literal}\nx = 1\n", best_effort=True)
        dumped = json.dumps(ir)
        assert "pyUnsupported" in dumped, literal
        assigns = [s for s in ir["body"] if s.get("node_type") == "Assign"]
        kept = [s for s in assigns if s.get("target", {}).get("id") == "x"]
        assert len(kept) == 1, literal
        assert kept[0]["value"]["value"] == 1


def test_strict_reports_the_literal_kind():
    for source, message in (("z = 2j\n", "complex"), ("b = b'hi'\n", "bytes")):
        try:
            translate_to_json(source, best_effort=False)
        except NotImplementedError as err:
            assert message in str(err), err
        else:
            raise AssertionError(f"{source!r} translated under --strict")


def test_ordinary_constants_still_dump():
    ir = _loads("x = 1\ny = 1.5\ns = 'hi'\nn = None\n", best_effort=True)
    assert "pyUnsupported" not in json.dumps(ir)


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
