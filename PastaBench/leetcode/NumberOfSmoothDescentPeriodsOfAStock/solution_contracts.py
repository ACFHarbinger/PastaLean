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

def getDescentPeriods(prices: List[int]) -> int:
    Requires(len(prices) >= 1)
    # A smooth descent period is a contiguous subarray where each step drops by exactly 1
    # (a single day always counts). The result is the number of such subarrays.
    Ensures(
        Result()
        == sum(
            1
            for i in range(len(prices))
            for j in range(i, len(prices))
            if all(prices[k - 1] - prices[k] == 1 for k in range(i + 1, j + 1))
        )
    )
    ans = 0
    i = 0
    n = len(prices)
    while i < n:
        Invariant(0 <= i)
        Invariant(i <= n)
        Invariant(ans >= 0)
        Decreases(n - i)
        j = i + 1
        while j < n and prices[j - 1] - prices[j] == 1:
            Invariant(0 <= j)
            Invariant(j <= n)
            Decreases(n - j)
            j += 1
        cnt = j - i
        Assert(cnt >= 1)
        ans += (1 + cnt) * cnt // 2
        i = j
    return ans