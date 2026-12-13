# Callee parameter types flow back to callers that pass a parameter through.
# `f`'s `d` is inferred `dict[str, int]` from the store; `g` and `h` only forward `d`,
# so they get the same type (otherwise Lean would see an untyped binder at `g`/`h`).

def f(d):
    d["a"] = 1
    return d["a"]


def g(d):
    return f(d)


def h(d):
    return g(d)


def inc(n):
    return n + 1


def twice_inc(n):
    return inc(inc(n))


def main():
    print(h({"a": 0}))
    print(twice_inc(3))


if __name__ == "__main__":
    main()
