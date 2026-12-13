# Walrus in a `while` test is re-evaluated each iteration (sentinel 0 stops the loop).
def read_until_zero(xs: list) -> int:
    i = 0
    total = 0
    while (v := xs[i]) != 0:
        total += v
        i += 1
    return total


def main():
    print(read_until_zero([1, 2, 3, 0, 99]))


if __name__ == "__main__":
    main()
