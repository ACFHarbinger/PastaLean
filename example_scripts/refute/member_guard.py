from contracts import *


# Membership in a constant collection: the members are read off the guard and drawn directly.
def in_small(x: int) -> int:
    Requires(x in [10, 20, 30, 40, 50])
    Ensures(Result() >= 0)
    if x == 40:
        return -1
    return 1
