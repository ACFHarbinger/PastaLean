from datetime import date, datetime, time, timedelta, timezone


if __name__ == "__main__":
    print(timedelta(hours=1.5), timedelta(minutes=1.5), timedelta(seconds=1.5))
    print(timedelta(milliseconds=1.5), timedelta(microseconds=1.5), timedelta(days=1.5), timedelta(weeks=1.5))
    print(timedelta(hours=0.1), timedelta(milliseconds=0.5), timedelta(microseconds=0.5))
    print(timedelta(hours=1, minutes=30.5), timedelta(days=-1.5), timedelta(hours=-0.5))
    print(timedelta(seconds=0.1, microseconds=0.1), timedelta(days=1, hours=0.5))

    for y, m, d in [(2024, 2, 28), (2024, 1, 1), (2015, 12, 31), (2009, 12, 31), (2020, 1, 1), (1, 1, 1), (9999, 12, 31)]:
        ic = date(y, m, d).isocalendar()
        print((y, m, d), ic, ic[0], ic[1], ic[2], ic.year, ic.week, ic.weekday)
    print(date.fromisocalendar(2024, 9, 3), date.fromisocalendar(2015, 53, 4), date.fromisocalendar(1, 1, 1))
    print(datetime.fromisocalendar(2020, 1, 3))
    try:
        date.fromisocalendar(2024, 54, 1)
    except ValueError as e:
        print("week:", e)
    try:
        date.fromisocalendar(2024, 1, 8)
    except ValueError as e:
        print("weekday:", e)

    utc = timezone.utc
    print(datetime.fromtimestamp(1700000000, utc), datetime.fromtimestamp(1700000000.123456, utc))
    print(datetime.utcfromtimestamp(1700000000), datetime.utcfromtimestamp(1700000000.123456))
    print(datetime.fromtimestamp(1700000000, timezone(timedelta(hours=5, minutes=30))))
    print(datetime.fromtimestamp(-0.5, utc), datetime.fromtimestamp(0.0000006, utc))

    d = datetime(2024, 2, 4, 14, 5, 9, 123456, tzinfo=timezone(timedelta(hours=5, minutes=30)))
    naive = datetime(2024, 2, 4, 14, 5, 9, 123456)
    print(d.strftime("%U %W %G %V %c %x %X %z %Z"))
    print(naive.strftime("%U %W %G %V %c %x %X %z %Z"))
    print(datetime(2024, 1, 1).strftime("%U %W %G %V %w %u %j"))
    print(datetime(2023, 1, 1).strftime("%U %W %G %V"))
    print(datetime(2024, 12, 31).strftime("%U %W %G %V"))
    print(datetime(2021, 1, 1).strftime("%U %W %G %V"))
    print(datetime(2024, 1, 1, tzinfo=utc).strftime("%z %Z"))
    print(datetime(2024, 1, 1, tzinfo=timezone(timedelta(hours=-4), "EDT")).strftime("%z %Z"))
    print(datetime(2024, 1, 1, tzinfo=timezone(timedelta(hours=5, minutes=30, seconds=1, microseconds=2))).strftime("%z"))
    print(date(2024, 2, 4).strftime("%c %x %X %z %Z"))
    print(time(14, 5, 9, tzinfo=utc).strftime("%z %Z %X"))

    pairs = [
        ("2024-02-04 14:05:09", "%Y-%m-%d %H:%M:%S"),
        ("04/02/24", "%d/%m/%y"),
        ("Sunday, 04 February 2024", "%A, %d %B %Y"),
        ("14:05:09.123456", "%H:%M:%S.%f"),
        ("02:05:09 PM", "%I:%M:%S %p"),
        ("12 AM", "%I %p"),
        ("2024 035", "%Y %j"),
        ("2024 05 0", "%Y %U %w"),
        ("2024 05 1", "%Y %W %w"),
        ("2024-W09-3", "%G-W%V-%u"),
        ("Sun Feb  4 14:05:09 2024", "%c"),
        ("02/04/24", "%x"),
        ("14:05:09", "%X"),
        ("2024-02-04 14:05:09+0530", "%Y-%m-%d %H:%M:%S%z"),
        ("2024-02-04 14:05:09+05:30", "%Y-%m-%d %H:%M:%S%z"),
        ("2024-02-04 14:05:09Z", "%Y-%m-%d %H:%M:%S%z"),
        ("69-01-01", "%y-%m-%d"),
        ("68-01-01", "%y-%m-%d"),
        ("2024 5", "%Y %m"),
        ("%", "%%"),
        ("feb", "%b"),
        ("1", "%f"),
    ]
    for s, fmt in pairs:
        print(repr(s), repr(fmt), datetime.strptime(s, fmt))
    try:
        datetime.strptime("2024-02-04 extra", "%Y-%m-%d")
    except ValueError as e:
        print("remain:", e)
    try:
        datetime.strptime("2024", "%Y-%m-%d")
    except ValueError as e:
        print("nomatch:", e)
    try:
        datetime.strptime("a", "%Q")
    except ValueError as e:
        print("bad:", e)
    try:
        datetime.strptime("a", "%")
    except ValueError as e:
        print("stray:", e)
