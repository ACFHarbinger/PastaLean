from contracts import *


# The comparison's operands are a call, not a variable: the instrumented copy must `let`-bind them
# so the distance thunk does not re-evaluate the call (which would change a non-terminating
# recursion into a second one). `sq` here is cheap; the probe still has to compile with the lets.
def sq(n: int) -> int:
    return n * n


def sq_small(n: int) -> int:
    Ensures(Result() >= 0)
    if sq(n) <= 100:
        if n == 7:
            return -1
    return 1
