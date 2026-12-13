# Mutating `global`: the name is threaded through the call graph (like `nonlocal`).
# `bump` rebinds `counter`; `main` sees the updates on subsequent calls and reads.
counter = 0


def bump(k: int) -> int:
    global counter
    counter += k
    return counter


def main():
    print(bump(2))
    print(bump(3))
    print(counter)


if __name__ == "__main__":
    main()
