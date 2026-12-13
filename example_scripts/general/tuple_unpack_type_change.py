# SSA on a type-mutating TUPLE unpack (ValidDate): `m, d, y = date[:2], …` binds strings, then
# `m, d = int(m), int(d)` changes those two names to ints. Each mutated name is versioned
# (`m'vN`) so `.isdigit()` stays on `String` and the later arithmetic on `Int`, instead of
# joining both to `PyAny` (which `pyIsDecimal` cannot take).
def parse_mdy(date: str) -> int:
    m, d, y = date[:2], date[3:5], date[6:]
    if not m.isdigit() or not d.isdigit() or not y.isdigit():
        return 0
    m, d = int(m), int(d)
    return m + d + len(y)


def main():
    print(parse_mdy("03-11-2000"))
    print(parse_mdy("xx-yy-zzzz"))


if __name__ == "__main__":
    main()
