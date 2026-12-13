# User exception classes participate in `except` matching (`class MyError(ValueError)`).

class MyError(ValueError):
    pass


class Worse(MyError):
    pass


def boom(kind: str):
    if kind == "mine":
        raise MyError("mine")
    if kind == "worse":
        raise Worse("worse")
    raise TypeError("other")


def catch_value(kind: str) -> str:
    try:
        boom(kind)
    except ValueError as e:
        return f"value:{e}"
    except TypeError as e:
        return f"type:{e}"
    return "none"


def catch_mine(kind: str) -> str:
    try:
        boom(kind)
    except MyError as e:
        return f"mine:{e}"
    except Exception as e:
        return f"other:{e}"


def main():
    print(catch_value("mine"), catch_value("worse"), catch_value("type"))
    print(catch_mine("mine"), catch_mine("worse"), catch_mine("type"))


if __name__ == "__main__":
    main()
