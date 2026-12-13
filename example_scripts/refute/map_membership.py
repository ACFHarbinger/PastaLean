from contracts import *


# `k in d` over a HashMap: the distance is to the nearest key, so a splice can put that key in `k`.
def has_key(k: int) -> int:
    Ensures(Result() >= 0)
    d = {1: 0, 10: 0, 100: 0}
    if k in d:
        return -1
    return 0
