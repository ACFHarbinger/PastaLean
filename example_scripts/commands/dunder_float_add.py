# A dunder whose declared argument and return types are not the class: `__add__(self, other: float)
# -> float` must be `PyHAdd C Float Float` (or `ℚ` in exact mode), not `PyHAdd C C C`.


class Offset:
    def __init__(self, x: float):
        self.x = x

    def __add__(self, other: float) -> float:
        return self.x + other


def main():
    print(Offset(1.5) + 2.5)


if __name__ == "__main__":
    main()
