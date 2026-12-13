import Libraries.datetime.Datetime

/-! ISO calendar, float `timedelta`, `strftime` extras, `strptime`, and POSIX timestamps. -/

namespace PALC.Libraries.datetime_test
open Libraries.datetime

#guard (_isocalendar_parts 2024 2 28) == (2024, (9, 3))
#guard (_isocalendar_parts 2015 12 31) == (2015, (53, 4))
#guard (_isocalendar_parts 2024 1 1) == (2024, (1, 1))
#guard (_isocalendar_parts 2023 1 1) == (2022, (52, 7))
#guard (_week_sun 0 1) == 0
#guard (_week_mon 0 1) == 1
#guard (_week_sun 6 1) == 1
#guard (_week_mon 6 1) == 0

private def tdParts (days seconds microseconds milliseconds minutes hours weeks : TdArg) : Int × Int × Int :=
  _timedelta_normalize days seconds microseconds milliseconds minutes hours weeks

#guard (tdParts (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.float 1.5) (.int 0)) == (0, (5400, 0))
#guard (tdParts (.int 0) (.int 0) (.int 0) (.int 0) (.float 1.5) (.int 0) (.int 0)) == (0, (90, 0))
#guard (tdParts (.int 0) (.float 1.5) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)) == (0, (1, 500000))
#guard (tdParts (.int 0) (.int 0) (.int 0) (.float 0.5) (.int 0) (.int 0) (.int 0)) == (0, (0, 500))
#guard (tdParts (.int 0) (.int 0) (.float 1.5) (.int 0) (.int 0) (.int 0) (.int 0)) == (0, (0, 2))
#guard (tdParts (.int 0) (.int 0) (.float 0.5) (.int 0) (.int 0) (.int 0) (.int 0)) == (0, (0, 0))
#guard (tdParts (.float 1.5) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 0)) == (1, (43200, 0))
#guard (tdParts (.int 0) (.int 0) (.int 0) (.int 0) (.int 0) (.int 12) (.int 0)) == (0, (43200, 0))

#guard (_isoweek_to_gregorian 2024 9 3) == .ok (2024, (2, 28))
#guard (_isoweek_to_gregorian 2015 53 4) == .ok (2015, (12, 31))

#guard (_split_timestamp 1700000000.0) == (1700000000, 0)

#guard
  (match _strptime_core "2024-02-04 14:05:09" "%Y-%m-%d %H:%M:%S" with
    | .ok r => (r.year, r.month, r.day, r.hour, r.minute, r.second)
    | .error _ => (0, (0, (0, (0, (0, 0)))))) ==
    (2024, (2, (4, (14, (5, 9)))))
#guard
  (match _strptime_core "02:05:09 PM" "%I:%M:%S %p" with
    | .ok r => r.hour
    | .error _ => -1) ==
    14
#guard
  (match _strptime_core "2024-W09-3" "%G-W%V-%u" with
    | .ok r => (r.year, r.month, r.day)
    | .error _ => (0, (0, 0))) ==
    (2024, (2, 28))
#guard
  (match _strptime_core "68-01-01" "%y-%m-%d" with
    | .ok r => r.year
    | .error _ => 0) ==
    2068
#guard
  (match _strptime_core "69-01-01" "%y-%m-%d" with
    | .ok r => r.year
    | .error _ => 0) ==
    1969

#guard
  (_strftime "%U %W %G %V %x %X" 2024 2 4 14 5 9 0 6 35) ==
    "05 05 2024 05 02/04/24 14:05:09"

end PALC.Libraries.datetime_test
