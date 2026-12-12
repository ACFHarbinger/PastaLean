# `with` desugars to `__enter__` / `try`/`finally` `__exit__`. The manager returns a
# value (no aliasing required); `__exit__` is a no-op that does not suppress.
class Box:
    def __enter__(self):
        return 42

    def __exit__(self, exc_type, exc, tb):
        return False


def main():
    with Box() as x:
        print(x)
    with Box() as y, Box() as z:
        print(y + z)


if __name__ == "__main__":
    main()
