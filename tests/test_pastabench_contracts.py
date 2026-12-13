#!/usr/bin/env python3
"""Regression checks for PastaBench contracts refute previously broke.

CPython checkers (no Lean): former witnesses must fail the precondition (or satisfy the
postcondition), and named-wrong Ensures must match the problem rather than the old false claim.

Run: `uv run python tests/test_pastabench_contracts.py`
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from pastalean.refute.obligations import collect, cpython_module  # noqa: E402

FAILURES: list[str] = []


def _load(rel: str):
    src = (ROOT / rel).read_text()
    obs = collect(src)
    ns: dict = {}
    exec(compile(cpython_module(src, obs), rel, "exec"), ns, ns)
    return src, obs, ns


def _ob(obs, name: str):
    for o in obs:
        if o.name == name:
            return o
    raise AssertionError(f"no obligation {name}")


def expect_blocked(rel: str, fn: str, args: dict, label: str) -> None:
    """A former refute witness is no longer a counterexample: pre fails, or chk holds."""
    _, obs, ns = _load(rel)
    ob = _ob(obs, fn)
    argv = [args[n] for n, _ in ob.params]
    try:
        if not ns[ob.pre_fn](*argv):
            return
    except Exception:
        return
    try:
        ok = ns[ob.chk_fn](*argv)
    except Exception as e:  # noqa: BLE001
        FAILURES.append(f"{label}: pre held and chk raised {type(e).__name__}: {e}")
        return
    if ok is False:
        FAILURES.append(f"{label}: pre held and Ensures is still False")


def expect_holds(rel: str, fn: str, args: dict, label: str) -> None:
    _, obs, ns = _load(rel)
    ob = _ob(obs, fn)
    argv = [args[n] for n, _ in ob.params]
    if not ns[ob.pre_fn](*argv):
        FAILURES.append(f"{label}: Requires rejected a legal input {args}")
        return
    if ns[ob.chk_fn](*argv) is not True:
        FAILURES.append(f"{label}: Ensures failed on legal input {args}")


def src_has(rel: str, *needles: str) -> None:
    text = (ROOT / rel).read_text()
    for n in needles:
        if n not in text:
            FAILURES.append(f"{rel}: missing {n!r}")


# --- named-wrong Ensures rewritten to the problem ---------------------------------

src_has(
    "PastaBench/leetcode/MirrorReflection/solution_contracts.py",
    "Requires(1 <= q)",
    "Requires(q <= p)",
    "gcd(p, q)",
)
src_has(
    "PastaBench/leetcode/CountTestedDevicesAfterTestOperations/solution_contracts.py",
    "Ensures(Result() == _tested_count(batteryPercentages))",
)
src_has(
    "PastaBench/leetcode/MaxSumOfAPairWithEqualSumOfDigits/solution_contracts.py",
    "all(v >= 1 for v in nums)",
    "_digit_sum",
)
expect_holds(
    "PastaBench/leetcode/MirrorReflection/solution_contracts.py",
    "mirrorReflection", {"p": 2, "q": 1}, "MirrorReflection p=2 q=1 is receptor 2",
)
expect_holds(
    "PastaBench/leetcode/MirrorReflection/solution_contracts.py",
    "mirrorReflection", {"p": 3, "q": 1}, "MirrorReflection p=3 q=1 is receptor 1",
)
expect_holds(
    "PastaBench/leetcode/CountTestedDevicesAfterTestOperations/solution_contracts.py",
    "countTestedDevices", {"batteryPercentages": [1, 1, 2, 1, 3]},
    "CountTestedDevices example",
)
expect_holds(
    "PastaBench/leetcode/MaxSumOfAPairWithEqualSumOfDigits/solution_contracts.py",
    "maximumSum", {"nums": [18, 43, 36, 13, 7]},
    "MaxSum equal digit-sum pair is not always -1",
)

# --- missing Requires the problem states ------------------------------------------

expect_blocked(
    "PastaBench/leetcode/FindPeakElement/solution_contracts.py",
    "findPeakElement", {"nums": [1, 1]}, "FindPeakElement plateau",
)
expect_blocked(
    "PastaBench/leetcode/FindMinimumInRotatedSortedArrayIi/solution_contracts.py",
    "findMin", {"nums": [1, 3, 2]}, "FindMin not a rotation of sorted",
)
expect_blocked(
    "PastaBench/leetcode/MinimumRightShiftsToSortTheArray/solution_contracts.py",
    "minimumRightShifts", {"nums": [1, 1]}, "MinimumRightShifts duplicates",
)
expect_holds(
    "PastaBench/leetcode/MinimumRightShiftsToSortTheArray/solution_contracts.py",
    "minimumRightShifts", {"nums": [1, 3, 2]}, "MinimumRightShifts unsortable is -1",
)
expect_holds(
    "PastaBench/leetcode/MinimumRightShiftsToSortTheArray/solution_contracts.py",
    "minimumRightShifts", {"nums": [3, 4, 5, 1, 2]}, "MinimumRightShifts example",
)
expect_blocked(
    "PastaBench/leetcode/FindTheDivisibilityArrayOfAString/solution_contracts.py",
    "divisibilityArray", {"word": "a", "m": 3}, "DivisibilityArray non-digit",
)
expect_blocked(
    "PastaBench/leetcode/PartitioningIntoMinimumNumberOfDeciBinaryNumbers/solution_contracts.py",
    "minPartitions", {"n": "a"}, "DeciBinary non-digit",
)
expect_blocked(
    "PastaBench/leetcode/BestSightseeingPair/solution_contracts.py",
    "maxScoreSightseeingPair", {"values": [-10, -10]}, "Sightseeing negative values",
)
expect_blocked(
    "PastaBench/leetcode/ContainerWithMostWater/solution_contracts.py",
    "maxArea", {"height": [0, -1]}, "ContainerWithMostWater negative height",
)
expect_blocked(
    "PastaBench/humaneval/CompareOne/solution_contracts.py",
    "compare_one", {"a": None, "b": 1}, "CompareOne None",
)
expect_blocked(
    "PastaBench/humaneval/CompareOne/solution_contracts.py",
    "compare_one", {"a": True, "b": False}, "CompareOne bools",
)
expect_blocked(
    "PastaBench/humaneval/CompareOne/solution_contracts.py",
    "compare_one", {"a": "", "b": "1"}, "CompareOne empty string",
)
expect_blocked(
    "PastaBench/humaneval/ProdSigns/solution_contracts.py",
    "prod_signs", {"arr": None}, "ProdSigns None",
)
expect_blocked(
    "PastaBench/humaneval/StringToMd5/solution_contracts.py",
    "string_to_md5", {"text": None}, "StringToMd5 None",
)
expect_blocked(
    "PastaBench/humaneval/ClosestInteger/solution_contracts.py",
    "closest_integer", {"value": None}, "ClosestInteger None",
)
expect_blocked(
    "PastaBench/humaneval/FruitDistribution/solution_contracts.py",
    "fruit_distribution", {"s": "a", "n": 3}, "FruitDistribution malformed",
)
expect_blocked(
    "PastaBench/humaneval/MaxElement/solution_contracts.py",
    "max_element", {"l": [None]}, "MaxElement None element",
)
expect_blocked(
    "PastaBench/humaneval/MaxElement/solution_contracts.py",
    "max_element", {"l": ["", 0]}, "MaxElement mixed types",
)
expect_blocked(
    "PastaBench/humaneval/Median/solution_contracts.py",
    "median", {"l": [None]}, "Median None element",
)
expect_blocked(
    "PastaBench/humaneval/Median/solution_contracts.py",
    "median", {"l": ["", 0]}, "Median mixed types",
)
expect_blocked(
    "PastaBench/humaneval/Monotonic/solution_contracts.py",
    "monotonic", {"l": [None, 0]}, "Monotonic None element",
)
expect_blocked(
    "PastaBench/humaneval/Monotonic/solution_contracts.py",
    "monotonic", {"l": ["", 0]}, "Monotonic mixed types",
)
expect_blocked(
    "PastaBench/humaneval/Maximum/solution_contracts.py",
    "maximum", {"arr": [[], True, True], "k": 1}, "Maximum non-int elements",
)
expect_blocked(
    "PastaBench/humaneval/Minpath/solution_contracts.py",
    "minPath", {"grid": [[1, 1], [1, 1]], "k": 2}, "Minpath duplicate cells",
)
expect_blocked(
    "PastaBench/humaneval/ParseNestedParens/solution_contracts.py",
    "parse_nested_parens", {"paren_string": ")"}, "ParseNestedParens unmatched close",
)
expect_blocked(
    "PastaBench/humaneval/Unique/solution_contracts.py",
    "unique", {"l": [None, 0]}, "Unique None element",
)
expect_blocked(
    "PastaBench/humaneval/Unique/solution_contracts.py",
    "unique", {"l": ["", 0]}, "Unique mixed types",
)
expect_blocked(
    "PastaBench/leetcode/QueueReconstructionByHeight/solution_contracts.py",
    "reconstructQueue", {"people": [[1, 1], [0, 0]]},
    "QueueReconstruction not reconstructable",
)
expect_blocked(
    "PastaBench/leetcode/QueueReconstructionByHeight/solution_contracts.py",
    "reconstructQueue", {"people": [[0, 0], [0, 0]]},
    "QueueReconstruction duplicate k=0",
)
expect_holds(
    "PastaBench/leetcode/QueueReconstructionByHeight/solution_contracts.py",
    "reconstructQueue",
    {"people": [[7, 0], [4, 4], [7, 1], [5, 0], [6, 1], [5, 2]]},
    "QueueReconstruction example",
)
expect_holds(
    "PastaBench/leetcode/MaximumValueAtAGivenIndexInABoundedArray/solution_contracts.py",
    "maxValue", {"n": 4, "index": 2, "maxSum": 6},
    "MaxValueAtIndex example n=4 index=2 maxSum=6",
)
expect_holds(
    "PastaBench/leetcode/MinimumNumberOfSwapsToMakeTheBinaryStringAlternating/solution_contracts.py",
    "minSwaps", {"s": "00"}, "MinSwaps impossible is -1",
)
expect_holds(
    "PastaBench/leetcode/MinimumNumberOfSwapsToMakeTheBinaryStringAlternating/solution_contracts.py",
    "minSwaps", {"s": "111000"}, "MinSwaps example",
)
expect_blocked(
    "PastaBench/humaneval/StrangeSortList/solution_contracts.py",
    "strange_sort_list", {"lst": [-6.75, [], 2.375]}, "StrangeSortList mixed types",
)
expect_blocked(
    "PastaBench/leetcode/CountNumberOfDistinctIntegersAfterReverseOperations/solution_contracts.py",
    "countDistinctIntegers", {"nums": [-1]}, "ReverseOps negative",
)
expect_blocked(
    "PastaBench/leetcode/FindTheDifference/solution_contracts.py",
    "findTheDifference", {"s": "1", "t": "-;"}, "FindTheDifference not s-plus-one-letter",
)
expect_blocked(
    "PastaBench/leetcode/CycleLengthQueriesInATree/solution_contracts.py",
    "cycleLengthQueries", {"n": 0, "queries": [[]]}, "CycleLengthQueries empty query",
)
expect_blocked(
    "PastaBench/leetcode/GoalParserInterpretation/solution_contracts.py",
    "interpret", {"command": "((al))"}, "GoalParser nested junk",
)
expect_holds(
    "PastaBench/leetcode/GoalParserInterpretation/solution_contracts.py",
    "interpret", {"command": "G()(al)"}, "GoalParser Goal",
)
expect_blocked(
    "PastaBench/leetcode/MaximumValueAfterInsertion/solution_contracts.py",
    "maxValue", {"n": "", "x": 0}, "MaxValueAfterInsertion empty",
)
expect_blocked(
    "PastaBench/leetcode/MinimumCostToEqualizeArray/solution_contracts.py",
    "minCostToEqualizeArray", {"nums": [-1, -1, 0], "cost1": 12, "cost2": 10},
    "MinCostToEqualizeArray non-positive",
)

expect_holds(
    "PastaBench/leetcode/FindPeakElement/solution_contracts.py",
    "findPeakElement", {"nums": [1, 2, 3, 1]}, "FindPeakElement example",
)
expect_holds(
    "PastaBench/humaneval/CompareOne/solution_contracts.py",
    "compare_one", {"a": 1, "b": "2,3"}, "CompareOne numeric string",
)
expect_holds(
    "PastaBench/humaneval/ProdSigns/solution_contracts.py",
    "prod_signs", {"arr": [1, 2, 2, -4]}, "ProdSigns example",
)


def main() -> int:
    for line in FAILURES:
        print(f"FAIL {line}")
    n = len(FAILURES)
    print(f"{n} failures" if n else "ok  all pastabench contract regressions")
    return 1 if n else 0


if __name__ == "__main__":
    raise SystemExit(main())
