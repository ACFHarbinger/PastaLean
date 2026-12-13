import PastaLean.PyAPI
import Std.Time
import Std.Tactic.Do

open PastaLean
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace Libraries.datetime

/-!
# Python's `datetime` module

`timedelta`, `date`, `time`, `datetime` and fixed-offset `timezone` (`UTC`, `timezone.utc`), with both
twins. Derived from CPython 3.14 `Lib/_pydatetime.py` (Copyright (c) 2001-2025 Python Software
Foundation, PSF License Version 2), first translated from Python by PastaLean: the proleptic Gregorian
ordinal arithmetic, field validation, normalisation and ISO formatting/parsing are CPython's.
The module is split as CPython's `_pydatetime.py` is laid out: `Basic` (ordinals, validation,
formatting, the clock), `Timedelta`, `Date`, `Timezone`, `Time`, `Datetime`. The clock
(`today()`, `now()`, naive `timestamp()`) is the system's in the runnable twin and the fixed unspecified
`nowUtcUs`/`localOffsetUs` in the provable one.

A program importing this library gets its class declarations from `Libraries/datetime/Mapping.lean`.
-/

def MINYEAR :=
  (1 : Int)

def MAXYEAR :=
  (9999 : Int)

def _DAYS_IN_MONTH :=
  [-(1 : Int), (31 : Int), (28 : Int), (31 : Int), (30 : Int), (31 : Int), (30 : Int), (31 : Int), (31 : Int),
    (30 : Int), (31 : Int), (30 : Int), (31 : Int)]

def _DAYS_BEFORE_MONTH :=
  [-(1 : Int), (0 : Int), (31 : Int), (59 : Int), (90 : Int), (120 : Int), (151 : Int), (181 : Int), (212 : Int),
    (243 : Int), (273 : Int), (304 : Int), (334 : Int)]

def _MONTHNAMES :=
  ["", "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

def _DAYNAMES :=
  ["", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]

def _FULL_MONTHNAMES :=
  ["", "January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November",
    "December"]

def _FULL_DAYNAMES :=
  ["", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]

def _DI400Y :=
  (146097 : Int)

def _DI100Y :=
  (36524 : Int)

def _DI4Y :=
  (1461 : Int)

def _is_leap := fun (year : Int) ↦
  if PastaLean.pyTruthy (year %ₚ (4 : Int) == (0 : Int)) then
    year %ₚ (100 : Int) != (0 : Int) || year %ₚ (400 : Int) == (0 : Int)
  else year %ₚ (4 : Int) == (0 : Int)

attribute [simp, taste_ingr] _is_leap

def _is_leap'rn := fun (year : Int) ↦
  if PastaLean.pyTruthy (year %ₚ (4 : Int) == (0 : Int)) then
    year %ₚ (100 : Int) != (0 : Int) || year %ₚ (400 : Int) == (0 : Int)
  else year %ₚ (4 : Int) == (0 : Int)

def _days_before_year := fun (year : Int) ↦
  let y := (year -ₚ (1 : Int) : Int)
  y *ₚ (365 : Int) +ₚ PastaLean.pyFloorDiv y (4 : Int) -ₚ PastaLean.pyFloorDiv y (100 : Int) +ₚ
    PastaLean.pyFloorDiv y (400 : Int)

attribute [simp, taste_ingr] _days_before_year

def _days_before_year'rn := fun (year : Int) ↦
  let y := (year -ₚ (1 : Int) : Int)
  y *ₚ (365 : Int) +ₚ PastaLean.pyFloorDiv y (4 : Int) -ₚ PastaLean.pyFloorDiv y (100 : Int) +ₚ
    PastaLean.pyFloorDiv y (400 : Int)

def _days_in_month := fun (year : Int) ↦ fun (month : Int) ↦
  if month = (2 : Int) ∧ PastaLean.pyTruthy (_is_leap year) = true then (29 : Int) else _DAYS_IN_MONTH⦋month⦌

attribute [simp, taste_ingr] _days_in_month

def _days_in_month'rn := fun (year : Int) ↦ fun (month : Int) ↦
  if month == (2 : Int) && PastaLean.pyTruthy (_is_leap'rn year) then (29 : Int) else _DAYS_IN_MONTH⦋month⦌

def _days_before_month := fun (year : Int) ↦ fun (month : Int) ↦
  Id.run
    (do
      let mut extra : Int := (0 : Int)
      if h_1 : month > (2 : Int) ∧ PastaLean.pyTruthy (_is_leap year) = true then 
        extra := (1 : Int)
      let p'_ret_1 := _DAYS_BEFORE_MONTH⦋month⦌ +ₚ extra
      return p'_ret_1)

attribute [simp, taste_ingr] _days_before_month

def _days_before_month'rn := fun (year : Int) ↦ fun (month : Int) ↦
  Id.run
    (do
      let mut extra : Int := (0 : Int)
      if h_1 : decide (month > (2 : Int)) && PastaLean.pyTruthy (_is_leap'rn year) then 
        extra := (1 : Int)
      let p'_ret_1 := _DAYS_BEFORE_MONTH⦋month⦌ +ₚ extra
      return p'_ret_1)

def _ymd2ord := fun (year : Int) ↦ fun (month : Int) ↦ fun (day : Int) ↦
  _days_before_year year +ₚ _days_before_month year month +ₚ day

attribute [simp, taste_ingr] _ymd2ord

def _ymd2ord'rn := fun (year : Int) ↦ fun (month : Int) ↦ fun (day : Int) ↦
  _days_before_year'rn year +ₚ _days_before_month'rn year month +ₚ day

def _ord2ymd := fun (n : Int) ↦
  Id.run
    (do
      let mut n := n
      n := n -ₚ (1 : Int)
      let p'_unpack_value_1 := PastaLean.pyDivmod n _DI400Y
      let p'_unpack_pair_1 := p'_unpack_value_1
      let mut n400 := Prod.fst p'_unpack_pair_1
      n := Prod.snd p'_unpack_pair_1
      let mut year := n400 *ₚ (400 : Int) +ₚ (1 : Int)
      let p'_unpack_value_2 := PastaLean.pyDivmod n _DI100Y
      let p'_unpack_pair_2 := p'_unpack_value_2
      let mut n100 := Prod.fst p'_unpack_pair_2
      n := Prod.snd p'_unpack_pair_2
      let p'_unpack_value_3 := PastaLean.pyDivmod n _DI4Y
      let p'_unpack_pair_3 := p'_unpack_value_3
      let mut n4 := Prod.fst p'_unpack_pair_3
      n := Prod.snd p'_unpack_pair_3
      let p'_unpack_value_4 := PastaLean.pyDivmod n (365 : Int)
      let p'_unpack_pair_4 := p'_unpack_value_4
      let mut n1 := Prod.fst p'_unpack_pair_4
      n := Prod.snd p'_unpack_pair_4
      year := year +ₚ (n100 *ₚ (100 : Int) +ₚ n4 *ₚ (4 : Int) +ₚ n1)
      if h_1 : n1 = (4 : Int) ∨ n100 = (4 : Int) then 
        let p'_ret_1 := (year -ₚ (1 : Int), ((12 : Int), (31 : Int)))
        return p'_ret_1
      let mut leapyear : Bool :=
        if PastaLean.pyTruthy (n1 == (3 : Int)) then n4 != (24 : Int) || n100 == (3 : Int) else n1 == (3 : Int)
      let mut month : Int := PastaLean.pyShiftRight (n +ₚ (50 : Int)) (5 : Int)
      let mut preceding : Int := _DAYS_BEFORE_MONTH⦋month⦌
      if h_2 : month > (2 : Int) ∧ PastaLean.pyTruthy leapyear = true then 
        preceding := preceding +ₚ (1 : Int)
      if h_3 : preceding > n then 
        month := month -ₚ (1 : Int)
        preceding := preceding -ₚ _DAYS_IN_MONTH⦋month⦌
        if h_4 : month = (2 : Int) ∧ PastaLean.pyTruthy leapyear = true then 
          preceding := preceding -ₚ (1 : Int)
      n := n -ₚ preceding
      let p'_ret_1 := (year, (month, n +ₚ (1 : Int)))
      return p'_ret_1)

attribute [simp, taste_ingr] _ord2ymd

def _ord2ymd'rn := fun (n : Int) ↦
  Id.run
    (do
      let mut n := n
      n := n -ₚ (1 : Int)
      let p'_unpack_value_1 := PastaLean.pyDivmod n _DI400Y
      let p'_unpack_pair_1 := p'_unpack_value_1
      let mut n400 := Prod.fst p'_unpack_pair_1
      n := Prod.snd p'_unpack_pair_1
      let mut year := n400 *ₚ (400 : Int) +ₚ (1 : Int)
      let p'_unpack_value_2 := PastaLean.pyDivmod n _DI100Y
      let p'_unpack_pair_2 := p'_unpack_value_2
      let mut n100 := Prod.fst p'_unpack_pair_2
      n := Prod.snd p'_unpack_pair_2
      let p'_unpack_value_3 := PastaLean.pyDivmod n _DI4Y
      let p'_unpack_pair_3 := p'_unpack_value_3
      let mut n4 := Prod.fst p'_unpack_pair_3
      n := Prod.snd p'_unpack_pair_3
      let p'_unpack_value_4 := PastaLean.pyDivmod n (365 : Int)
      let p'_unpack_pair_4 := p'_unpack_value_4
      let mut n1 := Prod.fst p'_unpack_pair_4
      n := Prod.snd p'_unpack_pair_4
      year := year +ₚ (n100 *ₚ (100 : Int) +ₚ n4 *ₚ (4 : Int) +ₚ n1)
      if h_1 : n1 == (4 : Int) || n100 == (4 : Int) then 
        let p'_ret_1 := (year -ₚ (1 : Int), ((12 : Int), (31 : Int)))
        return p'_ret_1
      let mut leapyear : Bool :=
        if PastaLean.pyTruthy (n1 == (3 : Int)) then n4 != (24 : Int) || n100 == (3 : Int) else n1 == (3 : Int)
      let mut month : Int := PastaLean.pyShiftRight (n +ₚ (50 : Int)) (5 : Int)
      let mut preceding : Int := _DAYS_BEFORE_MONTH⦋month⦌
      if h_2 : decide (month > (2 : Int)) && PastaLean.pyTruthy leapyear then 
        preceding := preceding +ₚ (1 : Int)
      if h_3 : preceding > n then 
        month := month -ₚ (1 : Int)
        preceding := preceding -ₚ _DAYS_IN_MONTH⦋month⦌
        if h_4 : month == (2 : Int) && PastaLean.pyTruthy leapyear then 
          preceding := preceding -ₚ (1 : Int)
      n := n -ₚ preceding
      let p'_ret_1 := (year, (month, n +ₚ (1 : Int)))
      return p'_ret_1)

/-- The provable twin's clock: one fixed but unspecified instant, as `ordinal * 86400000000 + µs of day`
(UTC), so a proof can rely on nothing about `today()`/`now()` beyond their types. -/
opaque nowUtcUs : Int

/-- The provable twin's local UTC offset (µs): fixed but unspecified. -/
opaque localOffsetUs : Int

def _now_utc_us : PastaLean.ProofMode.PyProofM Int := pure nowUtcUs

def _now_local_us : PastaLean.ProofMode.PyProofM Int := pure (nowUtcUs + localOffsetUs)

/-- µs from 0001-01-01 (ordinal 1) back to the ordinal origin, plus the Unix epoch's ordinal 719163. -/
def unixEpochUs : Int := 719163 * 86400000000

def _now_utc_us'rn : IO Int := do
  let t ← Std.Time.Timestamp.now
  return t.toNanosecondsSinceUnixEpoch.val / 1000 + unixEpochUs

def _now_local_us'rn : IO Int := do
  let t ← Std.Time.Timestamp.now
  let rules ← Std.Time.Database.defaultGetLocalZoneRules
  let offset := (rules.timezoneAt t).offset.second.val
  return t.toNanosecondsSinceUnixEpoch.val / 1000 + unixEpochUs + offset * 1000000

/-- Monday of ISO week 1 (the week containing the year's first Thursday), as a proleptic ordinal. -/
def _isoweek1monday (year : Int) : Int :=
  let firstday := _ymd2ord year (1 : Int) (1 : Int)
  let firstweekday := (firstday +ₚ (6 : Int)) %ₚ (7 : Int)
  let week1monday := firstday -ₚ firstweekday
  if firstweekday > (3 : Int) then week1monday +ₚ (7 : Int) else week1monday

attribute [simp, taste_ingr] _isoweek1monday

/-- `(iso_year, iso_week, iso_weekday)` with Monday = 1 … Sunday = 7. -/
def _isocalendar_parts (year : Int) (month : Int) (day : Int) : Int × Int × Int :=
  Id.run
    (do
      let mut year := year
      let today := _ymd2ord year month day
      let mut week1monday := _isoweek1monday year
      let p'_unpack_value_1 := PastaLean.pyDivmod (today -ₚ week1monday) (7 : Int)
      let mut week := Prod.fst p'_unpack_value_1
      let mut wday := Prod.snd p'_unpack_value_1
      if h_1 : week < (0 : Int) then
        year := year -ₚ (1 : Int)
        week1monday := _isoweek1monday year
        let p'_unpack_value_2 := PastaLean.pyDivmod (today -ₚ week1monday) (7 : Int)
        week := Prod.fst p'_unpack_value_2
        wday := Prod.snd p'_unpack_value_2
      else if h_2 : week ≥ (52 : Int) then
        if h_3 : today ≥ _isoweek1monday (year +ₚ (1 : Int)) then
          year := year +ₚ (1 : Int)
          week := (0 : Int)
      return (year, (week +ₚ (1 : Int), wday +ₚ (1 : Int))))

attribute [simp, taste_ingr] _isocalendar_parts

def _isoweek_to_gregorian (year : Int) (week : Int) (day : Int) : Except String (Int × Int × Int) :=
  if ¬(MINYEAR ≤ year ∧ year ≤ MAXYEAR) then
    .error s!"Year is out of range: {year}"
  else
    let week_ok :=
      if (0 : Int) < week ∧ week < (53 : Int) then true
      else if week = (53 : Int) then
        let first_weekday := _ymd2ord year (1 : Int) (1 : Int) %ₚ (7 : Int)
        first_weekday = (4 : Int) ∨ (first_weekday = (3 : Int) ∧ PastaLean.pyTruthy (_is_leap year) = true)
      else false
    if ¬week_ok then .error s!"Invalid week: {week}"
    else if ¬((0 : Int) < day ∧ day < (8 : Int)) then
      .error s!"Invalid day: {day} (range is [1, 7])"
    else
      let day_offset := (week -ₚ (1 : Int)) *ₚ (7 : Int) +ₚ (day -ₚ (1 : Int))
      let ord_day := _isoweek1monday year +ₚ day_offset
      .ok (_ord2ymd ord_day)

/-- Sunday-first week of year (`%U`): days before the first Sunday are week 0. `weekday` is Mon=0. -/
def _week_sun (weekday : Int) (yday : Int) : Int :=
  PastaLean.pyFloorDiv (yday +ₚ (6 : Int) -ₚ (weekday +ₚ (1 : Int)) %ₚ (7 : Int)) (7 : Int)

attribute [simp, taste_ingr] _week_sun

/-- Monday-first week of year (`%W`): days before the first Monday are week 0. `weekday` is Mon=0. -/
def _week_mon (weekday : Int) (yday : Int) : Int :=
  PastaLean.pyFloorDiv (yday +ₚ (6 : Int) -ₚ weekday) (7 : Int)

attribute [simp, taste_ingr] _week_mon

/-- Julian day of year from `%U`/`%W` plus a Monday=0 weekday, matching CPython `_calc_julian_from_U_or_W`. -/
def _julian_from_U_or_W (year : Int) (week_of_year : Int) (day_of_week : Int) (week_starts_Mon : Bool) : Int :=
  Id.run
    (do
      let mut first_weekday := (_ymd2ord year (1 : Int) (1 : Int) +ₚ (6 : Int)) %ₚ (7 : Int)
      let mut day_of_week := day_of_week
      if h_1 : ¬week_starts_Mon then
        first_weekday := (first_weekday +ₚ (1 : Int)) %ₚ (7 : Int)
        day_of_week := (day_of_week +ₚ (1 : Int)) %ₚ (7 : Int)
      let week_0_length := ((7 : Int) -ₚ first_weekday) %ₚ (7 : Int)
      if h_2 : week_of_year = (0 : Int) then
        return (1 : Int) +ₚ day_of_week -ₚ first_weekday
      let days_to_week := week_0_length +ₚ (7 : Int) *ₚ (week_of_year -ₚ (1 : Int))
      return (1 : Int) +ₚ days_to_week +ₚ day_of_week)

attribute [simp, taste_ingr] _julian_from_U_or_W

/-- `math.modf`: fractional part (same sign as `x`) and trunc-toward-zero integer part, as floats. -/
def _float_modf (x : Float) : Float × Float :=
  let i := PastaLean.pyFloatToInt x
  let iF := PastaLean.pyIntToFloat i
  (x - iF, iF)

/-- POSIX timestamp → `(unix seconds, microseconds)`, rounding the fraction half-even like CPython. -/
def _split_timestamp (t : Float) : Int × Int :=
  Id.run
    (do
      let p'_unpack := _float_modf t
      let mut tsec := PastaLean.pyFloatToInt (Prod.snd p'_unpack)
      let mut us := PastaLean.pyFloatRoundInt (Prod.fst p'_unpack * 1000000.0)
      if h_1 : us ≥ (1000000 : Int) then
        tsec := tsec +ₚ (1 : Int)
        us := us -ₚ (1000000 : Int)
      else if h_2 : us < (0 : Int) then
        tsec := tsec -ₚ (1 : Int)
        us := us +ₚ (1000000 : Int)
      return (tsec, us))

attribute [simp, taste_ingr] _split_timestamp

def _check_date_fields : Int → Int → Int → PastaLean.ProofMode.PyProofM Unit := fun (year : Int) ↦
  fun (month : Int) ↦ fun (day : Int) ↦ do
  if h_1 : ¬(MINYEAR ≤ year ∧ year ≤ MAXYEAR) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "year must be in {MINYEAR }..{MAXYEAR }, not {year}"))
  if h_2 : ¬((1 : Int) ≤ month ∧ month ≤ (12 : Int)) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "month must be in 1..12, not {month}"))
  let mut dim : Int := _days_in_month year month
  if h_3 : ¬((1 : Int) ≤ day ∧ day ≤ dim) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "day {day } must be in range 1..{dim } for month {month } in year {year}"))

attribute [simp] _check_date_fields

def _check_date_fields'rn : Int → Int → Int → PastaLean.PyExcept Unit := fun (year : Int) ↦ fun (month : Int) ↦
  fun (day : Int) ↦ do
  if h_1 : !(decide (MINYEAR ≤ year) && decide (year ≤ MAXYEAR)) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "year must be in {MINYEAR }..{MAXYEAR }, not {year}"))
  if h_2 : !(decide ((1 : Int) ≤ month) && decide (month ≤ (12 : Int))) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "month must be in 1..12, not {month}"))
  let mut dim : Int := _days_in_month'rn year month
  if h_3 : !(decide ((1 : Int) ≤ day) && decide (day ≤ dim)) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "day {day } must be in range 1..{dim } for month {month } in year {year}"))

def _check_time_fields : Int → Int → Int → Int → PastaLean.ProofMode.PyProofM Unit := fun (hour : Int) ↦
  fun (minute : Int) ↦ fun (second : Int) ↦ fun (microsecond : Int) ↦ do
  if h_1 : ¬((0 : Int) ≤ hour ∧ hour ≤ (23 : Int)) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "hour must be in 0..23, not {hour}"))
  if h_2 : ¬((0 : Int) ≤ minute ∧ minute ≤ (59 : Int)) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "minute must be in 0..59, not {minute}"))
  if h_3 : ¬((0 : Int) ≤ second ∧ second ≤ (59 : Int)) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "second must be in 0..59, not {second}"))
  if h_4 : ¬((0 : Int) ≤ microsecond ∧ microsecond ≤ (999999 : Int)) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "microsecond must be in 0..999999, not {microsecond}"))

attribute [simp] _check_time_fields

def _check_time_fields'rn : Int → Int → Int → Int → PastaLean.PyExcept Unit := fun (hour : Int) ↦
  fun (minute : Int) ↦ fun (second : Int) ↦ fun (microsecond : Int) ↦ do
  if h_1 : !(decide ((0 : Int) ≤ hour) && decide (hour ≤ (23 : Int))) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "hour must be in 0..23, not {hour}"))
  if h_2 : !(decide ((0 : Int) ≤ minute) && decide (minute ≤ (59 : Int))) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "minute must be in 0..59, not {minute}"))
  if h_3 : !(decide ((0 : Int) ≤ second) && decide (second ≤ (59 : Int))) then 
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString s! "second must be in 0..59, not {second}"))
  if h_4 : !(decide ((0 : Int) ≤ microsecond) && decide (microsecond ≤ (999999 : Int))) then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "microsecond must be in 0..999999, not {microsecond}"))

def _pad := fun (n : Int) ↦ fun (width : Int) ↦
  Id.run
    (do
      let mut s : String := PastaLean.pyStr (PastaLean.pyAbs n)
      while (PastaLean.pyLen s < width) do
        s := "0" +ₚ s
      if h_1 : n < (0 : Int) then 
        let p'_ret_1 := "-" +ₚ s
        return p'_ret_1
      return s)

attribute [simp, taste_ingr] _pad

def _pad'rn := fun (n : Int) ↦ fun (width : Int) ↦
  Id.run
    (do
      let mut s : String := PastaLean.pyStr (PastaLean.pyAbs n)
      while (PastaLean.pyLen s < width) do
        s := "0" +ₚ s
      if h_1 : n < (0 : Int) then 
        let p'_ret_1 := "-" +ₚ s
        return p'_ret_1
      return s)

def _format_time_auto := fun (hh : Int) ↦ fun (mm : Int) ↦ fun (ss : Int) ↦ fun (us : Int) ↦
  Id.run
    (do
      let mut s : String := _pad hh (2 : Int) +ₚ ":" +ₚ _pad mm (2 : Int) +ₚ ":" +ₚ _pad ss (2 : Int)
      if h_1 : PastaLean.pyTruthy us then 
        s := s +ₚ "." +ₚ _pad us (6 : Int)
      return s)

attribute [simp, taste_ingr] _format_time_auto

def _format_time_auto'rn := fun (hh : Int) ↦ fun (mm : Int) ↦ fun (ss : Int) ↦ fun (us : Int) ↦
  Id.run
    (do
      let mut s : String := _pad'rn hh (2 : Int) +ₚ ":" +ₚ _pad'rn mm (2 : Int) +ₚ ":" +ₚ _pad'rn ss (2 : Int)
      if h_1 : PastaLean.pyTruthy us then 
        s := s +ₚ "." +ₚ _pad'rn us (6 : Int)
      return s)

def _format_time : Int → Int → Int → Int → String → PastaLean.ProofMode.PyProofM String := fun (hh : Int) ↦
  fun (mm : Int) ↦ fun (ss : Int) ↦ fun (us : Int) ↦ fun (timespec : String) ↦ do
  let mut timespec := timespec
  if h_1 : timespec = "auto" then 
    if h_2 : PastaLean.pyTruthy us then 
      timespec := "microseconds"
    else
      timespec := "seconds"
  if h_2 : timespec = "hours" then 
    let p'_ret_1 := _pad hh (2 : Int)
    return p'_ret_1
  if h_3 : timespec = "minutes" then 
    let p'_ret_1 := _pad hh (2 : Int) +ₚ ":" +ₚ _pad mm (2 : Int)
    return p'_ret_1
  if h_4 : timespec = "seconds" then 
    let p'_ret_1 := _pad hh (2 : Int) +ₚ ":" +ₚ _pad mm (2 : Int) +ₚ ":" +ₚ _pad ss (2 : Int)
    return p'_ret_1
  if h_5 : timespec = "milliseconds" then 
    let p'_ret_1 :=
      _pad hh (2 : Int) +ₚ ":" +ₚ _pad mm (2 : Int) +ₚ ":" +ₚ _pad ss (2 : Int) +ₚ "." +ₚ
        _pad (PastaLean.pyFloorDiv us (1000 : Int)) (3 : Int)
    return p'_ret_1
  if h_6 : timespec = "microseconds" then 
    let p'_ret_1 :=
      _pad hh (2 : Int) +ₚ ":" +ₚ _pad mm (2 : Int) +ₚ ":" +ₚ _pad ss (2 : Int) +ₚ "." +ₚ _pad us (6 : Int)
    return p'_ret_1
  throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "Unknown timespec value"))

attribute [simp] _format_time

def _format_time'rn : Int → Int → Int → Int → String → PastaLean.PyExcept String := fun (hh : Int) ↦
  fun (mm : Int) ↦ fun (ss : Int) ↦ fun (us : Int) ↦ fun (timespec : String) ↦ do
  let mut timespec := timespec
  if h_1 : timespec == "auto" then 
    if h_2 : PastaLean.pyTruthy us then 
      timespec := "microseconds"
    else
      timespec := "seconds"
  if h_2 : timespec == "hours" then 
    let p'_ret_1 := _pad'rn hh (2 : Int)
    return p'_ret_1
  if h_3 : timespec == "minutes" then 
    let p'_ret_1 := _pad'rn hh (2 : Int) +ₚ ":" +ₚ _pad'rn mm (2 : Int)
    return p'_ret_1
  if h_4 : timespec == "seconds" then 
    let p'_ret_1 := _pad'rn hh (2 : Int) +ₚ ":" +ₚ _pad'rn mm (2 : Int) +ₚ ":" +ₚ _pad'rn ss (2 : Int)
    return p'_ret_1
  if h_5 : timespec == "milliseconds" then 
    let p'_ret_1 :=
      _pad'rn hh (2 : Int) +ₚ ":" +ₚ _pad'rn mm (2 : Int) +ₚ ":" +ₚ _pad'rn ss (2 : Int) +ₚ "." +ₚ
        _pad'rn (PastaLean.pyFloorDiv us (1000 : Int)) (3 : Int)
    return p'_ret_1
  if h_6 : timespec == "microseconds" then 
    let p'_ret_1 :=
      _pad'rn hh (2 : Int) +ₚ ":" +ₚ _pad'rn mm (2 : Int) +ₚ ":" +ₚ _pad'rn ss (2 : Int) +ₚ "." +ₚ _pad'rn us (6 : Int)
    return p'_ret_1
  throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "Unknown timespec value"))

def _parse_digits : String → Int → Int → PastaLean.ProofMode.PyProofM Int := fun (s : String) ↦
  fun (start : Int) ↦ fun (count : Int) ↦ do
  if h_1 : start +ₚ count > PastaLean.pyLen s then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "Invalid isoformat string: {PastaLean.PyPrintable.pyReprify s}"))
  let mut value : Int := (0 : Int)
  for i in (PastaLean.pyRange (start +ₚ count) start)do
    let mut c : String := s⦋i⦌
    if h_2 : c < "0" ∨ c > "9" then 
      throw
          (PastaLean.PyException.Raise "ValueError"
            (ToString.toString s! "Invalid isoformat string: {PastaLean.PyPrintable.pyReprify s}"))
    value := value *ₚ (10 : Int) +ₚ PastaLean.pyOrd c -ₚ (48 : Int)
  return value

attribute [simp] _parse_digits

def _parse_digits'rn : String → Int → Int → PastaLean.PyExcept Int := fun (s : String) ↦ fun (start : Int) ↦
  fun (count : Int) ↦ do
  if h_1 : start +ₚ count > PastaLean.pyLen s then 
    throw
        (PastaLean.PyException.Raise "ValueError"
          (ToString.toString s! "Invalid isoformat string: {PastaLean.PyPrintable.pyReprify s}"))
  let mut value : Int := (0 : Int)
  for i in (PastaLean.pyRange (start +ₚ count) start)do
    let mut c : String := s⦋i⦌
    if h_2 : decide (c < "0") || decide (c > "9") then 
      throw
          (PastaLean.PyException.Raise "ValueError"
            (ToString.toString s! "Invalid isoformat string: {PastaLean.PyPrintable.pyReprify s}"))
    value := value *ₚ (10 : Int) +ₚ PastaLean.pyOrd c -ₚ (48 : Int)
  return value

/-- One `strftime` conversion specifier. `zstr`/`Zstr` are `%z`/`%Z` (empty when naive). C locale for `%c`/`%x`/`%X`. -/
def _strftime_token (ch : String) (year : Int) (month : Int) (day : Int) (hour : Int) (minute : Int) (second : Int)
    (microsecond : Int) (weekday : Int) (yday : Int) (zstr : String) (Zstr : String) : String :=
  let iso := _isocalendar_parts year month day
  let gy := Prod.fst iso
  let gw := Prod.fst (Prod.snd iso)
  let h12 :=
    let h := hour %ₚ (12 : Int)
    if h = (0 : Int) then (12 : Int) else h
  let daySp := if day < (10 : Int) then " " +ₚ PastaLean.pyStr day else PastaLean.pyStr day
  if ch = "Y" then _pad year (4 : Int)
  else if ch = "y" then _pad (year %ₚ (100 : Int)) (2 : Int)
  else if ch = "m" then _pad month (2 : Int)
  else if ch = "d" then _pad day (2 : Int)
  else if ch = "H" then _pad hour (2 : Int)
  else if ch = "I" then _pad h12 (2 : Int)
  else if ch = "p" then if hour < (12 : Int) then "AM" else "PM"
  else if ch = "M" then _pad minute (2 : Int)
  else if ch = "S" then _pad second (2 : Int)
  else if ch = "f" then _pad microsecond (6 : Int)
  else if ch = "j" then _pad yday (3 : Int)
  else if ch = "a" then _DAYNAMES⦋weekday +ₚ (1 : Int)⦌
  else if ch = "A" then _FULL_DAYNAMES⦋weekday +ₚ (1 : Int)⦌
  else if ch = "b" then _MONTHNAMES⦋month⦌
  else if ch = "B" then _FULL_MONTHNAMES⦋month⦌
  else if ch = "w" then PastaLean.pyStr ((weekday +ₚ (1 : Int)) %ₚ (7 : Int))
  else if ch = "u" then PastaLean.pyStr (weekday +ₚ (1 : Int))
  else if ch = "U" then _pad (_week_sun weekday yday) (2 : Int)
  else if ch = "W" then _pad (_week_mon weekday yday) (2 : Int)
  else if ch = "G" then _pad gy (4 : Int)
  else if ch = "V" then _pad gw (2 : Int)
  else if ch = "c" then
    _DAYNAMES⦋weekday +ₚ (1 : Int)⦌ +ₚ " " +ₚ _MONTHNAMES⦋month⦌ +ₚ " " +ₚ daySp +ₚ " " +ₚ _pad hour (2 : Int) +ₚ
        ":" +ₚ _pad minute (2 : Int) +ₚ ":" +ₚ _pad second (2 : Int) +ₚ " " +ₚ _pad year (4 : Int)
  else if ch = "x" then _pad month (2 : Int) +ₚ "/" +ₚ _pad day (2 : Int) +ₚ "/" +ₚ _pad (year %ₚ (100 : Int)) (2 : Int)
  else if ch = "X" then _pad hour (2 : Int) +ₚ ":" +ₚ _pad minute (2 : Int) +ₚ ":" +ₚ _pad second (2 : Int)
  else if ch = "z" then zstr
  else if ch = "Z" then Zstr
  else if ch = "%" then "%"
  else "%" +ₚ ch

def _strftime (fmt : String) (year : Int) (month : Int) (day : Int) (hour : Int) (minute : Int) (second : Int)
    (microsecond : Int) (weekday : Int) (yday : Int) (zstr : String := "") (Zstr : String := "") : String :=
  Id.run
    (do
      let mut out : List String := []
      let mut i : Int := (0 : Int)
      let mut n : Int := PastaLean.pyLen fmt
      while (i < n) do
        let mut ch : String := fmt⦋i⦌
        i := i +ₚ (1 : Int)
        if h_1 : ch ≠ "%" ∨ i ≥ n then
          out := PastaLean.pyAppend out ch
          continue
        ch := fmt⦋i⦌
        i := i +ₚ (1 : Int)
        out :=
          PastaLean.pyAppend out
            (_strftime_token ch year month day hour minute second microsecond weekday yday zstr Zstr)
      let p'_ret_1 := PastaLean.pyStringJoin "" out
      return p'_ret_1)

attribute [simp, taste_ingr] _strftime

def _strftime'rn (fmt : String) (year : Int) (month : Int) (day : Int) (hour : Int) (minute : Int) (second : Int)
    (microsecond : Int) (weekday : Int) (yday : Int) (zstr : String := "") (Zstr : String := "") : String :=
  _strftime fmt year month day hour minute second microsecond weekday yday zstr Zstr

def _is_space_char (c : String) : Bool := c = " " ∨ c = "\t" ∨ c = "\n" ∨ c = "\r"

def _is_digit_char (c : String) : Bool := "0" ≤ c ∧ c ≤ "9"

def _eq_ci (a b : String) : Bool := PastaLean.pyStringLower a = PastaLean.pyStringLower b

def _take_int (s : String) (i : Int) (minD : Int) (maxD : Int) : Option (Int × Int) :=
  Id.run
    (do
      let n := PastaLean.pyLen s
      let mut j := i
      let mut val : Int := (0 : Int)
      let mut cnt : Int := (0 : Int)
      while (decide (j < n) && decide (cnt < maxD) && _is_digit_char s⦋j⦌) do
        val := val *ₚ (10 : Int) +ₚ PastaLean.pyOrd s⦋j⦌ -ₚ (48 : Int)
        j := j +ₚ (1 : Int)
        cnt := cnt +ₚ (1 : Int)
      if h_1 : cnt < minD then return none
      return some (val, j))

def _skip_space (s : String) (i : Int) : Option Int :=
  Id.run
    (do
      let n := PastaLean.pyLen s
      if h_1 : i ≥ n then return none
      if h_2 : ¬_is_space_char s⦋i⦌ then return none
      let mut j := i +ₚ (1 : Int)
      while (decide (j < n) && _is_space_char s⦋j⦌) do
        j := j +ₚ (1 : Int)
      return some j)

def _match_ci (s : String) (i : Int) (pat : String) : Option Int :=
  Id.run
    (do
      let plen := PastaLean.pyLen pat
      if h_1 : i +ₚ plen > PastaLean.pyLen s then return none
      let got := PastaLean.pySlice s (some i) (some (i +ₚ plen)) none
      if h_2 : ¬_eq_ci got pat then return none
      return some (i +ₚ plen))

def _match_name (s : String) (i : Int) (names : List String) : Option (Int × Int) :=
  Id.run
    (do
      let mut best : Option (Int × Int) := none
      let mut bestLen : Int := (0 : Int)
      let mut idx : Int := (0 : Int)
      for pat in names do
        if h_1 : PastaLean.pyTruthy pat then
          match _match_ci s i pat with
          | some j =>
            let len := j -ₚ i
            if h_2 : len > bestLen then
              best := some (idx, j)
              bestLen := len
          | none => pure ()
        idx := idx +ₚ (1 : Int)
      return best)

/-- Expand C-locale `%c`/`%x`/`%X` so the parser only sees primitive directives. -/
def _expand_locale_fmt (fmt : String) : String :=
  Id.run
    (do
      let mut out : List String := []
      let mut i : Int := (0 : Int)
      let n := PastaLean.pyLen fmt
      while (i < n) do
        let mut ch : String := fmt⦋i⦌
        i := i +ₚ (1 : Int)
        if h_1 : ch ≠ "%" ∨ i ≥ n then
          out := PastaLean.pyAppend out ch
          continue
        ch := fmt⦋i⦌
        i := i +ₚ (1 : Int)
        if h_2 : ch = "c" then
          out := PastaLean.pyAppend out "%a %b %d %H:%M:%S %Y"
        else if h_3 : ch = "x" then
          out := PastaLean.pyAppend out "%m/%d/%y"
        else if h_4 : ch = "X" then
          out := PastaLean.pyAppend out "%H:%M:%S"
        else
          out := PastaLean.pyAppend out ("%" +ₚ ch)
      return PastaLean.pyStringJoin "" out)

structure StrptimeResult where
  year : Int := 1900
  month : Int := 1
  day : Int := 1
  hour : Int := 0
  minute : Int := 0
  second : Int := 0
  microsecond : Int := 0
  /-- UTC offset in microseconds; `none` means naive. -/
  gmtoff : Option Int := none
  tzname : String := ""
  deriving Inhabited, Repr

def _strptime_core (data format : String) : Except String StrptimeResult :=
  Id.run
    (do
      let fmt := _expand_locale_fmt format
      let nfmt := PastaLean.pyLen fmt
      let ndata := PastaLean.pyLen data
      let mut fi : Int := (0 : Int)
      let mut di : Int := (0 : Int)
      let mut year : Option Int := none
      let mut iso_year : Option Int := none
      let mut month : Int := (1 : Int)
      let mut day : Int := (1 : Int)
      let mut hour : Int := (0 : Int)
      let mut minute : Int := (0 : Int)
      let mut second : Int := (0 : Int)
      let mut fraction : Int := (0 : Int)
      let mut weekday : Option Int := none
      let mut julian : Option Int := none
      let mut week_of_year : Option Int := none
      let mut week_starts_mon : Bool := false
      let mut iso_week : Option Int := none
      let mut gmtoff : Option Int := none
      let mut gmtoff_us : Int := (0 : Int)
      let mut tzname : String := ""
      let mut used_hour12 : Bool := false
      let mut ampm_pm : Option Bool := none
      let weekday_abbr := ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]
      let weekday_full := ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]
      let month_abbr := ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]
      let month_full :=
        ["january", "february", "march", "april", "may", "june", "july", "august", "september", "october", "november",
          "december"]
      let fail_match : Except String StrptimeResult :=
        .error s!"time data {PastaLean.PyPrintable.pyReprify data} does not match format {PastaLean.PyPrintable.pyReprify format}"
      while (fi < nfmt) do
        let mut ch : String := fmt⦋fi⦌
        fi := fi +ₚ (1 : Int)
        if h_ws : _is_space_char ch then
          match _skip_space data di with
          | none => return fail_match
          | some j => di := j
          continue
        if h_lit : ch ≠ "%" then
          match _match_ci data di ch with
          | none => return fail_match
          | some j => di := j
          continue
        if h_end : fi ≥ nfmt then
          return .error s!"stray % in format {PastaLean.PyPrintable.pyReprify format}"
        ch := fmt⦋fi⦌
        fi := fi +ₚ (1 : Int)
        if h_pct : ch = "%" then
          match _match_ci data di "%" with
          | none => return fail_match
          | some j => di := j
          continue
        if h_Y : ch = "Y" then
          match _take_int data di (4 : Int) (4 : Int) with
          | none => return fail_match
          | some (v, j) => year := some v; di := j
        else if h_y : ch = "y" then
          match _take_int data di (2 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            year := some (if v ≤ (68 : Int) then v +ₚ (2000 : Int) else v +ₚ (1900 : Int))
            di := j
        else if h_G : ch = "G" then
          match _take_int data di (4 : Int) (4 : Int) with
          | none => return fail_match
          | some (v, j) => iso_year := some v; di := j
        else if h_m : ch = "m" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_mr : ¬((1 : Int) ≤ v ∧ v ≤ (12 : Int)) then return fail_match
            month := v
            di := j
        else if h_d : ch = "d" then
          if h_dsp : di < ndata ∧ _is_space_char data⦋di⦌ ∧ di +ₚ (1 : Int) < ndata ∧ _is_digit_char data⦋di +ₚ (1 : Int)⦌ then
            let v := PastaLean.pyOrd data⦋di +ₚ (1 : Int)⦌ -ₚ (48 : Int)
            if h_dr : ¬((1 : Int) ≤ v ∧ v ≤ (9 : Int)) then return fail_match
            day := v
            di := di +ₚ (2 : Int)
          else
            match _take_int data di (1 : Int) (2 : Int) with
            | none => return fail_match
            | some (v, j) =>
              if h_dr : ¬((1 : Int) ≤ v ∧ v ≤ (31 : Int)) then return fail_match
              day := v
              di := j
        else if h_H : ch = "H" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Hr : ¬((0 : Int) ≤ v ∧ v ≤ (23 : Int)) then return fail_match
            hour := v
            used_hour12 := false
            di := j
        else if h_I : ch = "I" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Ir : ¬((1 : Int) ≤ v ∧ v ≤ (12 : Int)) then return fail_match
            hour := v
            used_hour12 := true
            di := j
        else if h_p : ch = "p" then
          match _match_ci data di "AM" with
          | some j => ampm_pm := some false; di := j
          | none =>
            match _match_ci data di "PM" with
            | none => return fail_match
            | some j => ampm_pm := some true; di := j
        else if h_M : ch = "M" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Mr : ¬((0 : Int) ≤ v ∧ v ≤ (59 : Int)) then return fail_match
            minute := v
            di := j
        else if h_S : ch = "S" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Sr : ¬((0 : Int) ≤ v ∧ v ≤ (61 : Int)) then return fail_match
            second := v
            di := j
        else if h_f : ch = "f" then
          match _take_int data di (1 : Int) (6 : Int) with
          | none => return fail_match
          | some (v, j) =>
            let digits := j -ₚ di
            let mut us := v
            let mut k : Int := digits
            while (k < (6 : Int)) do
              us := us *ₚ (10 : Int)
              k := k +ₚ (1 : Int)
            fraction := us
            di := j
        else if h_j : ch = "j" then
          match _take_int data di (1 : Int) (3 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_jr : ¬((1 : Int) ≤ v ∧ v ≤ (366 : Int)) then return fail_match
            julian := some v
            di := j
        else if h_a : ch = "a" then
          match _match_name data di weekday_abbr with
          | none => return fail_match
          | some (v, j) => weekday := some v; di := j
        else if h_A : ch = "A" then
          match _match_name data di weekday_full with
          | none => return fail_match
          | some (v, j) => weekday := some v; di := j
        else if h_b : ch = "b" then
          match _match_name data di month_abbr with
          | none => return fail_match
          | some (v, j) => month := v +ₚ (1 : Int); di := j
        else if h_B : ch = "B" then
          match _match_name data di month_full with
          | none => return fail_match
          | some (v, j) => month := v +ₚ (1 : Int); di := j
        else if h_w : ch = "w" then
          match _take_int data di (1 : Int) (1 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_wr : ¬((0 : Int) ≤ v ∧ v ≤ (6 : Int)) then return fail_match
            weekday := some (if v = (0 : Int) then (6 : Int) else v -ₚ (1 : Int))
            di := j
        else if h_u : ch = "u" then
          match _take_int data di (1 : Int) (1 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_ur : ¬((1 : Int) ≤ v ∧ v ≤ (7 : Int)) then return fail_match
            weekday := some (v -ₚ (1 : Int))
            di := j
        else if h_U : ch = "U" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Ur : ¬((0 : Int) ≤ v ∧ v ≤ (53 : Int)) then return fail_match
            week_of_year := some v
            week_starts_mon := false
            di := j
        else if h_W : ch = "W" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Wr : ¬((0 : Int) ≤ v ∧ v ≤ (53 : Int)) then return fail_match
            week_of_year := some v
            week_starts_mon := true
            di := j
        else if h_V : ch = "V" then
          match _take_int data di (1 : Int) (2 : Int) with
          | none => return fail_match
          | some (v, j) =>
            if h_Vr : ¬((1 : Int) ≤ v ∧ v ≤ (53 : Int)) then return fail_match
            iso_week := some v
            di := j
        else if h_Z : ch = "Z" then
          match _match_ci data di "UTC" with
          | some j => tzname := PastaLean.pySlice data (some di) (some j) none; di := j
          | none =>
            match _match_ci data di "GMT" with
            | none => return fail_match
            | some j => tzname := PastaLean.pySlice data (some di) (some j) none; di := j
        else if h_z : ch = "z" then
          if h_zbound : di ≥ ndata then return fail_match
          else if h_Zulu : data⦋di⦌ = "Z" then
            gmtoff := some (0 : Int)
            gmtoff_us := (0 : Int)
            di := di +ₚ (1 : Int)
          else
            if h_zs : data⦋di⦌ ≠ "+" ∧ data⦋di⦌ ≠ "-" then return fail_match
            let z0 := di
            let sign : Int := if data⦋di⦌ = "-" then -(1 : Int) else (1 : Int)
            di := di +ₚ (1 : Int)
            match _take_int data di (2 : Int) (2 : Int) with
            | none => return fail_match
            | some (hh, j1) =>
              di := j1
              let mut colon1 := false
              if h_c1 : di < ndata ∧ data⦋di⦌ = ":" then
                colon1 := true
                di := di +ₚ (1 : Int)
              match _take_int data di (2 : Int) (2 : Int) with
              | none => return fail_match
              | some (mm, j2) =>
                if h_mm : ¬((0 : Int) ≤ mm ∧ mm ≤ (59 : Int)) then return fail_match
                di := j2
                let mut ss : Int := (0 : Int)
                let mut us : Int := (0 : Int)
                if h_more : di < ndata ∧ (_is_digit_char data⦋di⦌ ∨ data⦋di⦌ = ":") then
                  if h_c2 : data⦋di⦌ = ":" then
                    if h_inc : ¬colon1 then
                      return .error s!"Inconsistent use of : in {PastaLean.pySlice data (some z0) none none}"
                    di := di +ₚ (1 : Int)
                  else if h_need : colon1 then
                    return .error s!"Inconsistent use of : in {PastaLean.pySlice data (some z0) none none}"
                  match _take_int data di (2 : Int) (2 : Int) with
                  | none => return fail_match
                  | some (sv, j3) =>
                    ss := sv
                    di := j3
                    if h_dot : di < ndata ∧ data⦋di⦌ = "." then
                      let dotAt := di +ₚ (1 : Int)
                      di := dotAt
                      match _take_int data di (1 : Int) (6 : Int) with
                      | none => return fail_match
                      | some (fv, j4) =>
                        let digits := j4 -ₚ di
                        let mut frac := fv
                        let mut k : Int := digits
                        while (k < (6 : Int)) do
                          frac := frac *ₚ (10 : Int)
                          k := k +ₚ (1 : Int)
                        us := frac
                        di := j4
                gmtoff := some (sign *ₚ (hh *ₚ (3600 : Int) +ₚ mm *ₚ (60 : Int) +ₚ ss))
                gmtoff_us := sign *ₚ us
        else
          return .error s!"'{ch}' is a bad directive in format {PastaLean.PyPrintable.pyReprify format}"
      if h_rest : di ≠ ndata then
        return .error s!"unconverted data remains: {PastaLean.pySlice data (some di) none none}"
      if h_h12 : used_hour12 then
        match ampm_pm with
        | some true => if hour ≠ (12 : Int) then hour := hour +ₚ (12 : Int)
        | _ => if hour = (12 : Int) then hour := (0 : Int)
      if h_iso1 : iso_year.isSome then
        if h_jiso : julian.isSome then
          return .error "Day of the year directive '%j' is not compatible with ISO year directive '%G'. Use '%Y' instead."
        if h_iso_need : iso_week.isNone ∨ weekday.isNone then
          return .error "ISO year directive '%G' must be used with the ISO week directive '%V' and a weekday directive ('%A', '%a', '%w', or '%u')."
      else if h_iso2 : iso_week.isSome then
        if h_iso3 : year.isNone ∨ weekday.isNone then
          return .error "ISO week directive '%V' must be used with the ISO year directive '%G' and a weekday directive ('%A', '%a', '%w', or '%u')."
        else
          return .error "ISO week directive '%V' is incompatible with the year directive '%Y'. Use the ISO year '%G' instead."
      let mut y : Int := year.getD (1900 : Int)
      let mut mo := month
      let mut da := day
      if h_week : julian.isNone ∧ weekday.isSome then
        if let some woy := week_of_year then
          if let some wd := weekday then
            julian := some (_julian_from_U_or_W y woy wd week_starts_mon)
        else if let some iy := iso_year then
          if let some iw := iso_week then
            if let some wd := weekday then
              match _isoweek_to_gregorian iy iw (wd +ₚ (1 : Int)) with
              | .error msg => return .error msg
              | .ok ymd =>
                y := Prod.fst ymd
                mo := Prod.fst (Prod.snd ymd)
                da := Prod.snd (Prod.snd ymd)
        if let some jneg := julian then
          if h_jneg : jneg ≤ (0 : Int) then
            y := y -ₚ (1 : Int)
            let yday := if PastaLean.pyTruthy (_is_leap y) then (366 : Int) else (365 : Int)
            julian := some (jneg +ₚ yday)
      if let some jday := julian then
        let ymd := _ord2ymd (_ymd2ord y (1 : Int) (1 : Int) +ₚ jday -ₚ (1 : Int))
        y := Prod.fst ymd
        mo := Prod.fst (Prod.snd ymd)
        da := Prod.snd (Prod.snd ymd)
      let off : Option Int :=
        match gmtoff with
        | none => none
        | some sec => some (sec *ₚ (1000000 : Int) +ₚ gmtoff_us)
      return .ok
        { year := y, month := mo, day := da, hour := hour, minute := minute, second := second, microsecond := fraction,
          gmtoff := off, tzname := tzname })

def _strptime (data format : String) : PastaLean.ProofMode.PyProofM StrptimeResult := do
  match _strptime_core data format with
  | .ok r => return r
  | .error msg => throw (PastaLean.PyException.Raise "ValueError" msg)

def _strptime'rn (data format : String) : PastaLean.PyExcept StrptimeResult := do
  match _strptime_core data format with
  | .ok r => return r
  | .error msg => throw (PastaLean.PyException.Raise "ValueError" msg)

end Libraries.datetime
