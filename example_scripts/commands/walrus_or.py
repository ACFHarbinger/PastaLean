# Walrus in an `or`-test: the right operand must NOT run when the left is truthy
# (`xs[0]` would IndexError on an empty list).
def first_or_compute(flag: bool, xs: list) -> int:
    if flag or (n := xs[0]) > 0:
        return 1 if flag else n
    return 0


def main():
    print(first_or_compute(True, []))
    print(first_or_compute(False, [7]))
    print(first_or_compute(False, [0]))


if __name__ == "__main__":
    main()
