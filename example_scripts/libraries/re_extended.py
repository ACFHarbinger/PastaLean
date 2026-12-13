import re

if __name__ == "__main__":
    print([m.group(0) for m in re.finditer(r"\d+", "a1b22c333")])
    print(re.subn(r"\d+", "#", "a1b22c333"))
    print(re.sub(r"\d+", lambda m: "[" + m.group(0) + "]", "a1b22"))
    print(re.subn(r"(\w+)=(\d+)", r"\2:\1", "x=1, y=22", count=1))
    DATE = re.compile(r"(?P<year>\d{4})-(?P<month>\d\d)-(?P<day>\d\d)")
    print(DATE.groups, DATE.groupindex)
    m = DATE.search("due 2024-03-10")
    if m:
        print(m.groupdict(), m.group("year"), m.group("month"))
    opt = re.search(r"(?P<a>a)|(?P<b>b)", "b")
    if opt:
        print(opt.groupdict())
    print(bool(re.fullmatch(r"a++ab", "aab")), bool(re.fullmatch(r"a+ab", "aab")))
    print(bool(re.fullmatch(r"(?>a+)ab", "aab")), bool(re.fullmatch(r"(?:a+)ab", "aab")))
    print(bool(re.fullmatch(r"(?>a+)b", "aab")), bool(re.fullmatch(r"(?>ab|a)b", "ab")))
    print(bool(re.fullmatch(r"a{1,3}+ab", "aaab")), bool(re.fullmatch(r"a{1,3}ab", "aaab")))
    p = re.compile(r"(\d+)")
    print([m.group(1) for m in p.finditer("12 34")], p.subn("#", "12 34"))
    print(p.sub(lambda m: "[" + m.group(1) + "]", "12 34"))
