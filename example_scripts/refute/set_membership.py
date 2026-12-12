from contracts import *


# `x in s` over a PySet: same nearest-element distance as a list of the set's members.
def has_member(x: int) -> int:
    Ensures(Result() >= 0)
    s = {1, 10, 100}
    if x in s:
        return -1
    return 0
