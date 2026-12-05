from contracts import *
import math
import numpy
import scipy.linalg


def sq(x: float) -> float:
    Requires(x >= 0.0)
    Ensures(Result() * Result() == x)
    return math.sqrt(x)


def identity_fixes_point(x: float, y: float):
    # 3×3 identity, row-major. Indices 2, 4 and 8 are past the two-element getitem lemmas.
    h = [1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0]
    rx = h[0] * x + h[1] * y + h[2]
    ry = h[3] * x + h[4] * y + h[5]
    w = h[6] * x + h[7] * y + h[8]
    Ensures(Result()[0] == x and Result()[1] == y)
    return (rx / w, ry / w)


def compose_then_apply(x: float, y: float):
    # Scale-2 then a unit homography. The contract is the composed map, not a copy of the body.
    a = [2.0, 0.0, 1.0, 0.0, 3.0, 0.0, 0.0, 0.0, 1.0]
    Ensures(Result()[0] == 2.0 * x + 1.0 and Result()[1] == 3.0 * y)
    return ((a[0] * x + a[2]) / a[8], (a[4] * y + a[5]) / a[8])


def lu_reconstruct(a: list[list[float]]):
    Requires(all(len(row) == len(a) for row in a))
    Ensures(Result() == a)
    t = scipy.linalg.lu(a)
    return numpy.matmul(numpy.matmul(t[0], t[1]), t[2])
