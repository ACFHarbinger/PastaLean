import numpy.linalg as la

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = la.det(a)
    i = la.inv(a)
    s = la.solve(a, b)
    n = la.norm(v)
    return d + n
