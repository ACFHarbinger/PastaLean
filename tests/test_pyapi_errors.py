"""CPython oracle for PyAPI errors that used to return a silent default.

Each case is a thunk CPython must raise with the given exception *type* (the message is not
compared). The Lean kinds are the same strings, checked in `PALC/PyAPI/TestRuntimeErrors.lean`.

Run with `uv run python tests/test_pyapi_errors.py`.
"""

from __future__ import annotations

from collections import deque

CASES: list[tuple[str, object, type[BaseException]]] = [
    ("xs[::0]", lambda: [1, 2, 3][::0], ValueError),
    ("s[::0]", lambda: "abc"[::0], ValueError),
    ("[].pop()", lambda: [].pop(), IndexError),
    ("[1].pop(5)", lambda: [1].pop(5), IndexError),
    ("deque().popleft()", lambda: deque().popleft(), IndexError),
    ("{}.pop('k')", lambda: {}.pop("k"), KeyError),
    ("set().remove(1)", lambda: set().remove(1), KeyError),
    ("set().pop()", lambda: set().pop(), KeyError),
    ("range(0, 10, 0)", lambda: list(range(0, 10, 0)), ValueError),
    ("int('oops')", lambda: int("oops"), ValueError),
    ("int('12', 2)", lambda: int("12", 2), ValueError),
    ("int('10', 1)", lambda: int("10", 1), ValueError),
    ("float('oops')", lambda: float("oops"), ValueError),
    ("eval('2+')", lambda: eval("2+"), SyntaxError),
    ("eval('1/0')", lambda: eval("1/0"), ZeroDivisionError),
    ("del xs[9]", lambda: [1].__delitem__(9), IndexError),
    ("del d['k']", lambda: {}.__delitem__("k"), KeyError),
    ("'ab'[5]", lambda: "ab"[5], IndexError),
    ("[1,2].index(9)", lambda: [1, 2].index(9), ValueError),
    ("[1,2].index(1, 5)", lambda: [1, 2].index(1, 5), ValueError),
    ("'{} {}'.format('a')", lambda: "{} {}".format("a"), IndexError),
    ("xs[::0] = [9]", lambda: [1, 2, 3, 4].__setitem__(slice(None, None, 0), [9]), ValueError),
    ("xs[::2] = [9]", lambda: [1, 2, 3, 4].__setitem__(slice(None, None, 2), [9]), ValueError),
    ("{}['k']", lambda: {}["k"], KeyError),
    ("5 // 0", lambda: 5 // 0, ZeroDivisionError),
]


def main() -> int:
    failures = 0
    for name, thunk, want in CASES:
        try:
            thunk()
        except want:
            print(f"ok   {name} -> {want.__name__}")
        except BaseException as err:
            failures += 1
            print(f"FAIL {name}: expected {want.__name__}, got {type(err).__name__}: {err}")
        else:
            failures += 1
            print(f"FAIL {name}: expected {want.__name__}, got a value")
    return failures


if __name__ == "__main__":
    raise SystemExit(main())
