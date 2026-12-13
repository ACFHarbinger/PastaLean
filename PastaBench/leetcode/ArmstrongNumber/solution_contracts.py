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

def isArmstrong(n: int) -> bool:
    # n is Armstrong iff the k-th powers of its decimal digits sum to n, k = number of digits.
    Requires(1 <= n)
    Requires(n <= 10 ** 8)
    Ensures(Result() == (sum(int(d) ** len(str(n)) for d in str(n)) == n))
    k = len(str(n))
    s, x = (0, n)
    while x:
        Invariant(x >= 0)
        Invariant(s >= 0)
        Decreases(x)
        s += (x % 10) ** k
        x //= 10
    return s == n
