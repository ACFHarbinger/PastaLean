# A library module (no `main`): top-level `normalize` and `det` collide with Mathlib at `_root_`.
# Wrapping every module — including ones without `main` — in `namespace PastaLean.User.Root` keeps
# the defs as `PastaLean.User.Root.normalize`. A cross-file importer enters the same namespace, so
# `from this import normalize` stays unqualified after `import`.


def normalize(xs: list[int]) -> int:
    return sum(xs)


def det(n: int) -> int:
    return n * n
