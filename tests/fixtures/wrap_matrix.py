from contracts import *
import math

def wrap(a: list[list[float]]) -> list[list[float]]:
    Requires(len(a) == 1)
    Requires(len(a[0]) == 1)
    Requires(a[0][0] >= 0.0)
    Ensures(Result() == a)
    return [[math.sqrt(a[0][0])]]
