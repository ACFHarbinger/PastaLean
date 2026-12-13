import scipy.linalg as sl

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = sl.det(a)
    i = sl.inv(a)
    s = sl.solve(a, b)
    n = sl.norm(v)
    return d + n
