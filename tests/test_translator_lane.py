"""IR stamps for user exception classes and raising lambdas.

Run: `python tests/test_translator_lane.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import (  # noqa: E402
    annotate_lambda_exception_effects,
    collect_exception_parents,
    mark_exception_classes,
    stamp_optional_list_args,
    translate_to_json,
)


def test_user_exception_class_is_stamped():
    ir = json.loads(translate_to_json(
        "class MyError(ValueError):\n    pass\n\nclass Worse(MyError):\n    pass\n",
        best_effort=False,
    ))
    classes = {s["name"]: s for s in ir["body"] if s.get("node_type") == "ClassDef"}
    assert classes["MyError"].get("_exception_class") is True
    assert classes["MyError"].get("_exception_parent") == "ValueError"
    assert classes["Worse"].get("_exception_class") is True
    assert classes["Worse"].get("_exception_parent") == "MyError"


def test_plain_class_is_not_an_exception():
    ir = json.loads(translate_to_json("class Point:\n    pass\n", best_effort=False))
    cls = ir["body"][0]
    assert cls["node_type"] == "ClassDef"
    assert not cls.get("_exception_class")


def test_raising_lambda_is_stamped():
    ir = json.loads(translate_to_json(
        "def boom():\n    raise ValueError('x')\n\nf = lambda: boom()\nf()\n",
        best_effort=False,
    ))
    annotate_lambda_exception_effects(ir)
    assigns = [s for s in ir["body"] if s.get("node_type") == "Assign"]
    lam = next(s["value"] for s in assigns if s.get("target", {}).get("id") == "f")
    assert lam["node_type"] == "Lambda"
    assert lam.get("effect_mode") != "except"
    calls = [s["value"] for s in ir["body"] if s.get("node_type") == "Expr"]
    assert any(c.get("effect_mode") == "except" and c.get("func", {}).get("id") == "f" for c in calls)


def test_none_default_annotated_param_is_optional():
    ir = json.loads(translate_to_json(
        "class TZ:\n    pass\n\n"
        "class Clock:\n"
        "    def __init__(self, tz: TZ = None):\n"
        "        self._tz = tz\n",
        best_effort=False,
    ))
    clock = next(s for s in ir["body"] if s.get("name") == "Clock")
    init = next(m for m in clock["methods"] if m["name"] == "__init__")
    tz_arg = next(a for a in init["args"]["args"] if a["arg"] == "tz")
    ann = tz_arg["annotation"]
    assert ann["node_type"] == "Subscript"
    assert ann["value"]["id"] == "Optional"
    field = next(f for f in clock["fields"] if f["name"] == "_tz")
    fann = field["annotation"]
    assert fann["node_type"] == "Subscript"
    assert fann["value"]["id"] == "Optional"


def test_optional_list_literal_is_stamped():
    ir = json.loads(translate_to_json(
        "from typing import List, Optional\n"
        "def count(xs: Optional[List[int]]) -> int:\n"
        "    return 0 if xs is None else len(xs)\n"
        "count([])\ncount([1])\ncount(None)\n",
        best_effort=False,
    ))
    stamp_optional_list_args(ir)
    lists = []
    def walk(n):
        if isinstance(n, list):
            for x in n:
                walk(x)
            return
        if isinstance(n, dict):
            if n.get("node_type") == "List":
                lists.append(n)
            for v in n.values():
                walk(v)
    walk(ir)
    assert any(lst.get("_wrap_some") and lst.get("elts") == [] for lst in lists)
    assert any(lst.get("_wrap_some") and lst.get("elts") for lst in lists)


def test_mark_exception_classes_is_order_independent():
    ir = {
        "node_type": "Module",
        "body": [
            {"node_type": "ClassDef", "name": "Worse", "bases": [{"node_type": "Name", "id": "MyError"}],
             "fields": [], "methods": []},
            {"node_type": "ClassDef", "name": "MyError", "bases": [{"node_type": "Name", "id": "ValueError"}],
             "fields": [], "methods": []},
        ],
    }
    mark_exception_classes(ir)
    names = {s["name"]: s for s in ir["body"]}
    assert names["MyError"]["_exception_parent"] == "ValueError"
    assert names["Worse"]["_exception_parent"] == "MyError"


def test_collect_exception_parents_is_child_unique():
    ir = json.loads(translate_to_json(
        "class MyError(ValueError):\n    pass\n\nclass Worse(MyError):\n    pass\n",
        best_effort=False,
    ))
    assert collect_exception_parents(ir) == [["MyError", "ValueError"], ["Worse", "MyError"]]
    assert collect_exception_parents({"node_type": "Module", "body": []}) == []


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
