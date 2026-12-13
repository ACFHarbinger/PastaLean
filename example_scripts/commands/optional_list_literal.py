# A list literal coerced to an `Optional[list]` parameter (`count([])`) must not stick on the
# empty list's element type.
from typing import List, Optional


def count(xs: Optional[List[int]]) -> int:
    if xs is None:
        return -1
    return len(xs)


def main():
    print(count(None), count([1, 2]), count([]))


if __name__ == "__main__":
    main()
