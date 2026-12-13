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


def _pyramid_sum(x: int, cnt: int) -> int:
    # Sum of cnt terms starting at x and decreasing by 1, floored at 1.
    return (x + x - cnt + 1) * cnt // 2 if x >= cnt else (x + 1) * x // 2 + cnt - x


def maxValue(n: int, index: int, maxSum: int) -> int:
    Requires(n > 0)
    Requires(0 <= index)
    Requires(index < n)
    # The minimum possible sum of an array of n positive integers is n (all 1s).
    Requires(maxSum >= n)

    # The result must be at least 1, since all array elements must be positive.
    Ensures(Result() >= 1)
    # The total array sum for the returned value must not exceed maxSum.
    Ensures(_pyramid_sum(Result() - 1, index) + _pyramid_sum(Result(), n - index) <= maxSum)
    # The returned value must be maximal: either it's maxSum itself, or the
    # next integer value would cause the sum to exceed the constraint.
    Ensures(Result() == maxSum or _pyramid_sum(Result(), index) + _pyramid_sum(Result() + 1, n - index) > maxSum)

    left, right = (1, maxSum)
    while left < right:
        # Invariants for the binary search.
        Invariant(1 <= left)
        Invariant(left <= right)
        Invariant(right <= maxSum)
        # The core invariant: `left` is always a feasible solution candidate.
        Invariant(_pyramid_sum(left - 1, index) + _pyramid_sum(left, n - index) <= maxSum)
        # The search space `right - left` shrinks each iteration.
        Decreases(right - left)

        mid = left + right + 1 >> 1
        if _pyramid_sum(mid - 1, index) + _pyramid_sum(mid, n - index) <= maxSum:
            # `mid` is a possible answer. Since we seek the maximum, we record
            # it and try for a larger one.
            left = mid
        else:
            # `mid` is too large.
            right = mid - 1
    return left