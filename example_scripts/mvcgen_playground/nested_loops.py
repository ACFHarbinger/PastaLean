from contracts import *


# Three nested `range` loops. Each carries the length of the list it builds, including the
# innermost accumulator that has no `Invariant` of its own (mvcgen still needs a bullet).
def matmul3(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    Requires(len(a) == 3)
    Requires(len(b) == 3)
    Requires(all(len(r) == 3 for r in a))
    Requires(all(len(r) == 3 for r in b))
    Ensures(len(Result()) == 3)
    out = []
    for i in range(3):
        Invariant(len(out) == i)
        row = []
        for j in range(3):
            Invariant(len(row) == j)
            s = 0.0
            for k in range(3):
                s = s + a[i][k] * b[k][j]
            row.append(s)
        out.append(row)
    return out
