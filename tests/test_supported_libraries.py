"""Supported-library discovery must follow Mapping.lean, and the README must match it.

`Libraries/Linalg` is shared Lean, not a Python module. `json`, `datetime`, and `re` are shims.

Run: `python tests/test_supported_libraries.py` (no Lean backend, no pytest).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pastalean.transpile.driver import get_supported_libraries, translate_to_json  # noqa: E402

LIBRARIES = ROOT / "Libraries"


def test_only_mapping_directories_are_libraries():
    libs = get_supported_libraries()
    expected = {
        p.name for p in LIBRARIES.iterdir()
        if p.is_dir() and (p / "Mapping.lean").is_file()
    }
    assert libs == expected
    assert "Linalg" not in libs
    assert {"json", "datetime", "re", "math", "passta"} <= libs


def test_import_linalg_is_foreign_and_json_is_not():
    linalg = json.loads(translate_to_json("import Linalg\n", best_effort=False))
    assert linalg["body"][0]["names"][0]["foreign"] is True
    js = json.loads(translate_to_json("import json\n", best_effort=False))
    assert js["body"][0]["names"][0]["foreign"] is False


def test_readme_lists_every_shim_and_not_linalg():
    para = (ROOT / "README.md").read_text(encoding="utf-8").split("## Libraries", 1)[1]
    para = para.split("### How to add", 1)[0]
    for name in sorted(get_supported_libraries()):
        assert f"`{name}`" in para, name
    assert "Linalg" not in para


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
