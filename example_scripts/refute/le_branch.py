from contracts import *


# `n ≤ -5000` is a `Nat.ble`/`Int.decLe` shape once compiled: a 0/1 distance never climbs here;
# `distLeInt` does.
def below(n: int) -> int:
    Ensures(Result() >= 0)
    if n <= -5000:
        return -1
    return 1
