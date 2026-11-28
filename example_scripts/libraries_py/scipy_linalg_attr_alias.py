import scipy as sp

def demo(a: list[list[float]], v: list[float]):
    d = sp.linalg.det(a)
    n = sp.linalg.norm(v)
    return d + n
