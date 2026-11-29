from contracts import *
import math

def sq(x: float) -> float:
    Requires(x >= 0.0)
    Ensures(Result() * Result() == x)
    return math.sqrt(x)
