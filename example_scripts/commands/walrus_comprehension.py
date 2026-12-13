# Walrus in a comprehension: unfolded to a loop so each `:=` runs per iteration.
def positives(xs: list) -> list:
    return [y for x in xs if (y := x * 2) > 10]


def doubled(xs: list) -> list:
    return [(y := x + 1) for x in xs]


def main():
    print(positives([3, 6, 8, 1]))
    print(doubled([10, 20]))


if __name__ == "__main__":
    main()
