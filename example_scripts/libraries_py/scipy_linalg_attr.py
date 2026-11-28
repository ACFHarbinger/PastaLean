import scipy.linalg

def demo(a: list[list[float]], v: list[float]):
    d = scipy.linalg.det(a)
    n = scipy.linalg.norm(v)
    return d + n
