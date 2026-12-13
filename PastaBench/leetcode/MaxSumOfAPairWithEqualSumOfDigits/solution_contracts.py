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


def _digit_sum(n: int) -> int:
    s, x = 0, n
    while x:
        s += x % 10
        x //= 10
    return s


def maximumSum(nums: List[int]) -> int:
    Requires(len(nums) >= 1)
    Requires(all(v >= 1 for v in nums))
    Ensures(Result() >= -1)
    # Max nums[i]+nums[j] over i < j with equal digit sums, or -1 if no such pair.
    Ensures(
        Result() == max(
            [nums[i] + nums[j]
             for i in range(len(nums))
             for j in range(i + 1, len(nums))
             if _digit_sum(nums[i]) == _digit_sum(nums[j])]
            or [-1]
        )
    )
    d = defaultdict(int)
    ans = -1
    for v in nums:
        Invariant(ans >= -1)
        Invariant(all(val >= 0 for val in d.values()))
        x, y = (0, v)
        while y:
            Invariant(y >= 0)
            Invariant(x >= 0)
            Decreases(y)
            x += y % 10
            y //= 10
        if x in d:
            ans = max(ans, d[x] + v)
        d[x] = max(d[x], v)
    return ans