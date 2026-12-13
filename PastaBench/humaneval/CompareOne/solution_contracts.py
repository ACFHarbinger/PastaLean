from contracts import *


def _numeric(x) -> bool:
    s = str(x).replace(",", ".")
    t = s[1:] if s[:1] == "-" else s
    if t.count(".") > 1:
        return False
    return t.replace(".", "").isdigit()


def compare_one(a, b):
    """
    Create a function that takes integers, floats, or strings representing
    real numbers, and returns the larger variable in its given variable type.
    Return None if the values are equal.
    Note: If a real number is represented as a string, the floating point might be . or ,

    compare_one(1, 2.5) ➞ 2.5
    compare_one(1, "2,3") ➞ "2,3"
    compare_one("5,1", "6") ➞ "6"
    compare_one("1", 1) ➞ None
    """
    Requires(a is not None)
    Requires(b is not None)
    # bool is a subclass of int; the problem takes integers, floats, or numeric strings, not bools.
    Requires(type(a) == int or type(a) == float or type(a) == str)
    Requires(type(b) == int or type(b) == float or type(b) == str)
    Requires(_numeric(a))
    Requires(_numeric(b))
    # The postcondition captures the full behavior: the result is determined by the numeric
    # values of the inputs, after normalizing string representations.
    Ensures(
        (float(str(a).replace(",", ".")) == float(str(b).replace(",", ".")) and Result() is None) or
        (float(str(a).replace(",", ".")) > float(str(b).replace(",", ".")) and Result() == a) or
        (float(str(a).replace(",", ".")) < float(str(b).replace(",", ".")) and Result() == b)
    )

    num_a = float(str(a).replace(",", "."))
    num_b = float(str(b).replace(",", "."))
    if num_a == num_b:
        # This assert confirms the condition for this path, directly matching the first
        # case of the postcondition.
        Assert(num_a == num_b)
        return None
    
    # This assert establishes the state for the fall-through case, narrowing down the
    # possibilities for the prover.
    Assert(num_a != num_b)
    return a if num_a > num_b else b