import scipy.linalg

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = scipy.linalg.det(a)
    i = scipy.linalg.inv(a)
    s = scipy.linalg.solve(a, b)
    n = scipy.linalg.norm(v)
    return d + n
