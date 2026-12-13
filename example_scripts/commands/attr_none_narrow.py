# `if self._tz is not None: self._tz.f()` — method call on an Optional attribute, without a local.

class TZ:
    def __init__(self, label: str):
        self._label = label

    def label(self) -> str:
        return self._label


class Clock:
    def __init__(self, tz: TZ = None):
        self._tz = tz

    def name(self) -> str:
        if self._tz is not None:
            return self._tz.label()
        return "naive"


def main():
    print(Clock().name())
    print(Clock(TZ("UTC")).name())


if __name__ == "__main__":
    main()
