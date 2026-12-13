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

def _goal_tokens(s: str) -> bool:
    i = 0
    while i < len(s):
        if s[i] == "G":
            i += 1
        elif s[i:i + 2] == "()":
            i += 2
        elif s[i:i + 4] == "(al)":
            i += 4
        else:
            return False
    return True


def interpret(command: str) -> str:
    """
    Interprets a command string according to specific replacement rules:
    - "()" is replaced by "o"
    - "(al)" is replaced by "al"
    """
    Requires(len(command) >= 1)
    Requires(_goal_tokens(command))
    Ensures(len(Result()) <= len(command))
    Ensures(Result().count('G') == command.count('G'))
    Ensures("()" not in Result())
    Ensures("(al)" not in Result())
    return command.replace('()', 'o').replace('(al)', 'al')