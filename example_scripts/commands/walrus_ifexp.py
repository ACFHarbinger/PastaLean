# Walrus in an `if`-expression branch: split so the assignment runs only on that branch.
def pick(c: bool, a: int, b: int) -> int:
    x = (y := a + 1) if c else b
    return x


def main():
    print(pick(True, 3, 9), pick(False, 3, 9))


if __name__ == "__main__":
    main()
