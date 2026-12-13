# A `try`/`except` whose body `return`s a value. Lean's `try`/`catch` observing used to infer
# `pure a✝ : PUnit` against the returned `ℤ`; the exception-monad lowering now nests the try as
# a `PyExcept` term so those `return`s are `pure` of the inner `do`.

def parse_int(s):
    try:
        return int(s)
    except:
        return -1


def parse_int_named(s):
    try:
        return int(s)
    except Exception as err:
        return -1


def parse_int_value_error(s: str) -> int:
    try:
        return int(s)
    except ValueError:
        return -1


def main():
    print(parse_int("12"))
    print(parse_int_named("7"))
    print(parse_int_value_error("3"))
