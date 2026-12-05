"""Unsupported `del` targets must degrade, not disappear into a compiling no-op.

`del name` and `del name[i]` still produce a Delete node. A slice, attribute, or nested
target raises, so best-effort replaces the statement.

Run: `python tests/test_del_targets.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import translate_to_json  # noqa: E402


def _body(source: str, *, best_effort: bool) -> list:
    ir = json.loads(translate_to_json(source, best_effort=best_effort))
    return ir["body"][0]["body"]


def test_index_and_name_delete_stay():
    body = _body(
        "def drop(xs):\n    del xs[0]\n    del xs\n    return xs\n",
        best_effort=False,
    )
    deletes = [s for s in body if s.get("node_type") == "Delete"]
    assert len(deletes) == 2
    assert deletes[0]["targets"][0]["node_type"] == "Subscript"
    assert deletes[1]["targets"][0]["id"] == "xs"


def test_slice_attribute_and_nested_degrade():
    for stmt in ("del xs[1:3]", "del obj.field", "del xs[0][1]"):
        body = _body(
            f"def drop(xs, obj):\n    {stmt}\n    return xs\n",
            best_effort=True,
        )
        dumped = json.dumps(body)
        assert "pyUnsupported" in dumped, stmt
        assert not any(s.get("node_type") == "Delete" for s in body), stmt
        assert any(s.get("node_type") == "Return" for s in body), stmt


def test_strict_rejects_a_slice_delete():
    try:
        translate_to_json("def drop(xs):\n    del xs[1:3]\n", best_effort=False)
    except NotImplementedError as err:
        assert "slice" in str(err), err
    else:
        raise AssertionError("slice del translated under --strict")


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
