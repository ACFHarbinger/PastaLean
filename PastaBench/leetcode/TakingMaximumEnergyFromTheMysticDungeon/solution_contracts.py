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
inf = float('inf')

def maximumEnergy(energy: List[int], k: int) -> int:
    # 1 <= energy.length; 1 <= k <= energy.length - 1; -1000 <= energy[i] <= 1000.
    Requires(len(energy) >= 1)
    Requires(k >= 1)
    Requires(k <= len(energy) - 1)
    Requires(all(-1000 <= x for x in energy))
    Requires(all(x <= 1000 for x in energy))
    # Starting at magician `start`, absorb energy[start], energy[start+k], ... until
    # the next teleport would fall off the line. The result is the best such path.
    Ensures(Result() == max(
        sum(energy[i] for i in range(start, len(energy), k))
        for start in range(len(energy))
    ))
    ans = -inf
    n = len(energy)
    for i in range(n - k, n):
        j, s = (i, 0)
        while j >= 0:
            # This invariant is crucial for proving memory safety of `energy[j]`.
            # j >= 0 is the loop condition.
            # j starts at i < n and only decreases (since k > 0), so j < n.
            Invariant(0 <= j < n)
            # This invariant captures that we are moving along an arithmetic
            # progression with common difference k.
            Invariant((i - j) % k == 0)
            # The loop terminates because j strictly decreases and is bounded below by 0.
            Decreases(j)

            s += energy[j]
            ans = max(ans, s)
            j -= k
    return ans