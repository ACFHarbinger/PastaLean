from contracts import *


# The precondition is a closed window; drawing `x` inside it (not from `[-size, size]`) is what
# makes the body reachable.
def in_window(x: int) -> int:
    Requires(1000 < x < 1100)
    Ensures(Result() >= 0)
    if x == 1050:
        return -1
    return 1
