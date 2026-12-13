# Tuple-unpack in a comprehension over `zip` of float lists. Index form `xs[i]*ys[i]` already
# compiled; the unpack form used to ascribe `ℚ × ℚ` over a `List (Float × Float)` iterable.


def dot(xs: list[float], ys: list[float]) -> float:
    return sum(a * b for a, b in zip(xs, ys))


def main():
    print(dot([1.0, 2.0, 3.0], [4.0, 5.0, 6.0]))


if __name__ == "__main__":
    main()
