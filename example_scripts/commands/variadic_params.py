# Variadic parameters. `def f(*nums, **opts)` used to parse but never bind (`Unknown identifier
# nums`). They are now a list and a dict; call sites pack extra positionals and keywords.

def total(*nums):
    return sum(nums)


def tagged(*nums, **opts):
    return sum(nums) + len(opts)


def head_tail(head, *rest):
    return head + sum(rest)


def with_sep(*parts, sep=""):
    out = ""
    for p in parts:
        if out:
            out = out + sep
        out = out + p
    return out


def main():
    print(total(1, 2, 3))
    print(total())
    xs = [4, 5]
    print(total(*xs))
    print(tagged(1, 2, extra=3))
    print(tagged())
    print(head_tail(10, 1, 2))
    print(with_sep("a", "b", "c", sep="-"))
    d = {"extra": 1}
    print(tagged(9, **d))
