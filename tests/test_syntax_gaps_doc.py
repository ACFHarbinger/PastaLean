"""docs/syntax-gaps.md must not list shipped libraries as unsupported.

Run: `python tests/test_syntax_gaps_doc.py` (no Lean, no pytest).
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs" / "syntax-gaps.md"

_SHIPPED = ("json", "datetime", "collections", "itertools", "re", "hashlib", "random")
_ABSENT = ("logging", "os", "sys", "threading", "csv", "asyncio")


def _section_b() -> str:
    text = DOC.read_text(encoding="utf-8")
    return text.split("## B.", 1)[1].split("## Done", 1)[0]


def test_section_b_names_only_missing_shims_as_unsupported():
    section = _section_b()
    assert "foreign by design" not in section
    bullet = next(line for line in section.splitlines() if "no shim" in line)
    for name in _ABSENT:
        assert f"`{name}`" in bullet, name
    for name in _SHIPPED:
        assert f"`{name}`" not in bullet, name
        assert f"`{name}`" in section


def test_name_collision_is_scoped_to_modules_without_main():
    text = DOC.read_text(encoding="utf-8")
    assert "when the module has no `main`" in text
    assert "namespace «_PyProgram»" in text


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
