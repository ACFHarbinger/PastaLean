from scipy import linalg

def demo(a: list[list[float]], v: list[float]):
    d = linalg.det(a)
    n = linalg.norm(v)
    return d + n
