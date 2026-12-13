"""Call-site `**expr` is `kw_unpacks`, never a keyword named null.

A `**kwargs` parameter absorbs those unpacks in Lean (`packVariadicCalls`).
Leftover `**` (e.g. `print(**d)`) is refused at codegen, not silently dropped.

Run: `python tests/test_call_keywords.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import translate_to_json  # noqa: E402


def _call_of(source: str) -> dict:
    ir = json.loads(translate_to_json(source, best_effort=False))
    stmt = ir["body"][-1]
    return stmt["value"] if "value" in stmt else stmt


def test_starstar_is_kw_unpacks_not_null():
    call = _call_of("f(**d)\n")
    assert call["node_type"] == "Call"
    dumped = json.dumps(call)
    assert '"null"' not in dumped
    assert "null" not in call.get("keywords", {})
    unpacks = call.get("kw_unpacks") or []
    assert len(unpacks) == 1
    assert unpacks[0]["node_type"] == "Name" and unpacks[0]["id"] == "d"


def test_starstar_does_not_collapse_empty_dict_ctor():
    call = _call_of("dict(**d)\n")
    assert call["node_type"] == "Call"
    assert call["func"]["id"] == "dict"
    assert call.get("kw_unpacks")


def test_named_keywords_are_unchanged():
    call = _call_of("f(x=1)\n")
    assert call["node_type"] == "Call"
    assert set(call["keywords"]) == {"x"}
    assert call["keywords"]["x"]["value"] == 1
    assert not call.get("kw_unpacks")


def test_vararg_and_kwarg_are_bound_in_ir():
    ir = json.loads(translate_to_json(
        "def f(*nums, **opts):\n    return nums\n", best_effort=False))
    fn = next(s for s in ir["body"] if s.get("node_type") == "FunctionDef")
    args = fn["args"]
    assert args["vararg"]["arg"] == "nums"
    assert args["kwarg"]["arg"] == "opts"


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
