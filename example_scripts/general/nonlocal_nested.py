# `nonlocal` rebind of a scalar: closure conversion threads `total` through `add`.
def accumulate(xs: list) -> int:
    total = 0

    def add(x: int) -> None:
        nonlocal total
        total += x

    for x in xs:
        add(x)
    return total


def main():
    print(accumulate([1, 2, 3]))


if __name__ == "__main__":
    main()
