from numpy.linalg import det, inv, solve, norm

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = det(a)
    i = inv(a)
    s = solve(a, b)
    n = norm(v)
    return d + n
