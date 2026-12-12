# Unconditional walrus: hoisted to an assignment before the enclosing statement.
def bind(n: int) -> int:
    if (x := n + 1) > 0:
        return x * 2
    return 0


def twice(n: int) -> int:
    return (y := n) + y


def main():
    print(bind(3), bind(-2), twice(5))


if __name__ == "__main__":
    main()
