from scipy.linalg import det, norm

def demo(a: list[list[float]], v: list[float]):
    d = det(a)
    n = norm(v)
    return d + n
