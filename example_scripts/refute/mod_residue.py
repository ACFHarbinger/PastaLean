from contracts import *


# A residue class of a large prime: without a `%` distance the search is blind; with `distModEq`
# the nearest congruent value is logged and spliced onto the input (`n % 997 == 13`).
def residue(n: int) -> int:
    Ensures(Result() >= 0)
    if n % 997 == 13:
        return -1
    return 1
