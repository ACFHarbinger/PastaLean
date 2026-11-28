from numpy import linalg

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = linalg.det(a)
    i = linalg.inv(a)
    s = linalg.solve(a, b)
    n = linalg.norm(v)
    return d + n
