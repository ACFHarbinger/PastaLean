# A lambda whose body raises is an action: calling it awaits and the exception propagates.
from datetime import timedelta


def boom():
    raise ValueError("nope")


def main():
    f = lambda: boom()
    try:
        f()
        print("no")
    except ValueError as e:
        print("caught", e)
    g = lambda: timedelta(days=10**9)
    try:
        g()
        print("no-td")
    except OverflowError:
        print("overflow")
    try:
        (lambda: boom())()
        print("no-inline")
    except ValueError:
        print("inline")


if __name__ == "__main__":
    main()
