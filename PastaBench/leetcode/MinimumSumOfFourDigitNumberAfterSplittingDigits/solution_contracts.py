from contracts import *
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

def _min_digit_split_sum(num: int) -> int:
    """Min sum of two integers that together use each of num's four digits (leading zeros allowed)."""
    return min(
        min(int("".join(p[:k])) + int("".join(p[k:])) for k in range(1, 4))
        for p in permutations(str(num), 4)
    )


def minimumSum(num: int) -> int:
    num_0 = num
    Requires(1000 <= num)
    Requires(num <= 9999)
    # THE POINT: Result is the min sum of two integers whose digits together
    # are a permutation of num's four digits (leading zeros allowed).
    Ensures(Result() == _min_digit_split_sum(num_0))
    nums = []
    while num:
        Invariant(num >= 0)
        Decreases(num)
        nums.append(num % 10)
        num //= 10
    Assert(len(nums) == 4)
    nums.sort()
    Assert(nums[0] <= nums[1] and nums[1] <= nums[2] and nums[2] <= nums[3])
    return 10 * (nums[0] + nums[1]) + nums[2] + nums[3]