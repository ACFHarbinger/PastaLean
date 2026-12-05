"""The wheel must ship every runtime subpackage.

`backend/client.py` imports `pastalean.refute`, so a package list that omits `refute` makes
`import pastalean` fail from a non-editable install. Editable installs hide this because the
checkout stays on `sys.path`.

Run: `python tests/test_package_layout.py` (no Lean, no pytest).
"""

from __future__ import annotations

import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Dev-only package: the typeinfer front-end tests, not imported by the CLI.
_DEV_ONLY = {"pastalean.typeinfer.tests"}


def _declared_packages() -> set[str]:
    cfg = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    return set(cfg["tool"]["setuptools"]["packages"])


def _runtime_packages() -> set[str]:
    found = {"pastalean"}
    for init in (ROOT / "src").rglob("__init__.py"):
        rel = init.parent.relative_to(ROOT / "src")
        if rel == Path("."):
            continue
        found.add("pastalean." + ".".join(rel.parts))
    return found - _DEV_ONLY


def test_declared_packages_cover_runtime_subpackages():
    declared = _declared_packages()
    missing = _runtime_packages() - declared
    assert not missing, f"pyproject.toml packages omits {sorted(missing)}"
    assert "pastalean.refute" in declared
    assert "pastalean.transpile.contract_qa" in declared
    assert "pastalean.typeinfer.tests" not in declared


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
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
