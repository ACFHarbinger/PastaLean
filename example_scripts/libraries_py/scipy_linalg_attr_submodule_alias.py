import scipy.linalg as sl

def demo(a: list[list[float]], v: list[float]):
    d = sl.det(a)
    n = sl.norm(v)
    return d + n
