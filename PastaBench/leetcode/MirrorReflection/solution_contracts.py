import random
import functools
import collections
import string
import math
import datetime
from typing import *
from functools import *
from collections import *
from itertools import *
from heapq import *
from bisect import *
from string import *
from operator import *
from math import *

from contracts import *


def mirrorReflection(p: int, q: int) -> int:
    # 1 <= q <= p <= 1000; the room is a square of side p and the first hit is at height q.
    Requires(1 <= q)
    Requires(q <= p)
    # Unfolding the room: reduce by gcd, then the receptor is 1 when both reduced sides are odd,
    # 0 when the reduced width is odd (and height even), else 2.
    Ensures(
        Result() == (
            1 if (p // gcd(p, q)) % 2 == 1 and (q // gcd(p, q)) % 2 == 1
            else 0 if (p // gcd(p, q)) % 2 == 1
            else 2
        )
    )
    g = gcd(p, q)
    Assert(g > 0)
    p = p // g % 2
    Assert(p == 0 or p == 1)
    q = q // g % 2
    Assert(q == 0 or q == 1)
    if p == 1 and q == 1:
        return 1
    Assert(not (p == 1 and q == 1))
    return 0 if p == 1 else 2