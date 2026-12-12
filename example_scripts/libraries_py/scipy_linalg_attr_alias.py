import scipy as sp

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = sp.linalg.det(a)
    i = sp.linalg.inv(a)
    s = sp.linalg.solve(a, b)
    n = sp.linalg.norm(v)
    return d + n
