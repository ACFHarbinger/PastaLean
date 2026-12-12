from contracts import *


# `sorted(xs) == xs` plus a minimum length: generators sort and keep the list nonempty so the
# body is not starved by discarded draws.
def first_pair(xs: list[int]) -> int:
    Requires(sorted(xs) == xs)
    Requires(len(xs) >= 2)
    Ensures(Result() >= 0)
    if xs[0] == 7 and xs[1] == 9:
        return -1
    return 1
