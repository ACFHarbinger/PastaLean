import numpy as np

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = np.linalg.det(a)
    i = np.linalg.inv(a)
    s = np.linalg.solve(a, b)
    n = np.linalg.norm(v)
    return d + n
