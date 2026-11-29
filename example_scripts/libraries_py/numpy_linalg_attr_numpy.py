import numpy

def demo(a: list[list[float]], b: list[list[float]], v: list[float]):
    d = numpy.linalg.det(a)
    i = numpy.linalg.inv(a)
    s = numpy.linalg.solve(a, b)
    n = numpy.linalg.norm(v)
    return d + n
