from contracts import *


def int_to_mini_roman(number):
    """
    Given a positive integer, obtain its roman numeral equivalent as a string,
    and return it in lowercase.
    Restrictions: 1 <= num <= 1000

    Examples:
    >>> int_to_mini_roman(19) == 'xix'
    >>> int_to_mini_roman(152) == 'clii'
    >>> int_to_mini_roman(426) == 'cdxxvi'
    """
    Requires(1 <= number)
    Requires(number <= 1000)
    # Canonical lowercase roman: one glyph-group per decimal place, standard subtractive form.
    Ensures(Result() == (
        ["", "m"][number // 1000]
        + ["", "c", "cc", "ccc", "cd", "d", "dc", "dcc", "dccc", "cm"][(number // 100) % 10]
        + ["", "x", "xx", "xxx", "xl", "l", "lx", "lxx", "lxxx", "xc"][(number // 10) % 10]
        + ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix"][number % 10]
    ))

    m = ["", "m"]
    c = ["", "c", "cc", "ccc", "cd", "d", "dc", "dcc", "dccc", "cm"]
    x = ["", "x", "xx", "xxx", "xl", "l", "lx", "lxx", "lxxx", "xc"]
    i = ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix"]
    thousands = m[number // 1000]
    hundreds = c[(number % 1000) // 100]
    tens = x[(number % 100) // 10]
    ones = i[number % 10]
    return thousands + hundreds + tens + ones
