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

def _tested_count(batteryPercentages: List[int]) -> int:
    # Device i is tested iff its battery still exceeds the number of devices already tested
    # (each prior test decrements every later battery by 1, floored at 0).
    t = 0
    for x in batteryPercentages:
        t += x > t
    return t


def countTestedDevices(batteryPercentages: List[int]) -> int:
    Requires(all(x >= 0 for x in batteryPercentages))
    Ensures(Result() == _tested_count(batteryPercentages))
    ans = 0
    for x in batteryPercentages:
        ans += x > ans
    return ans