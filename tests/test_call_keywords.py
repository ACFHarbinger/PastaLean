"""`f(**d)` must not be encoded as a keyword argument named null.

Run: `python tests/test_call_keywords.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import translate_to_json  # noqa: E402


def test_starstar_degrades_under_best_effort():
    ir = json.loads(translate_to_json("print(**{'sep': '|'})\nx = 1\n", best_effort=True))
    dumped = json.dumps(ir)
    assert "pyUnsupported" in dumped
    assert '"null"' not in dumped
    kept = [s for s in ir["body"] if s.get("target", {}).get("id") == "x"]
    assert len(kept) == 1 and kept[0]["value"]["value"] == 1


def test_starstar_is_rejected_when_strict():
    try:
        translate_to_json("print(**{'sep': '|'})\n", best_effort=False)
    except NotImplementedError as err:
        assert "**" in str(err), err
    else:
        raise AssertionError("** unpacking translated under --strict")


def test_named_keywords_are_unchanged():
    ir = json.loads(translate_to_json("f(x=1)\n", best_effort=False))
    call = ir["body"][0]["value"]
    assert call["node_type"] == "Call"
    assert set(call["keywords"]) == {"x"}
    assert call["keywords"]["x"]["value"] == 1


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
