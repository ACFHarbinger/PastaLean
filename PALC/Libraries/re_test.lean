import Libraries.re.Api

/-! `re` runtime: possessive / atomic matching, `finditer`/`subn`/`groupdict`/`groupindex`. -/

namespace PALC.Libraries.re_test
open Libraries.re

#guard ((compile "a++ab").fullmatch "aab").isNone
#guard ((compile "a+ab").fullmatch "aab").isSome
#guard ((compile "(?>a+)ab").fullmatch "aab").isNone
#guard ((compile "(?:a+)ab").fullmatch "aab").isSome
#guard ((compile "(?>a+)b").fullmatch "aab").isSome
#guard ((compile "(?>ab|a)b").fullmatch "ab").isNone
#guard ((compile "(?:ab|a)b").fullmatch "ab").isSome
#guard ((compile "a{1,3}+ab").fullmatch "aaab").isNone
#guard ((compile "a{1,3}ab").fullmatch "aaab").isSome

#guard (findall r"\d+" "a1b22c333").map (fun g => g.items.head?.getD none) ==
        [some "1", some "22", some "333"]
#guard (subn r"\d+" "#" "a1b22c333") == ("a#b#c#", (3 : Int))
#guard (sub r"\d+" (fun m : Match => "[" ++ m.text 0 ++ "]") "a1b22") == "a[1]b[22]"

def DATE := compile r"(?P<year>\d{4})-(?P<month>\d\d)-(?P<day>\d\d)"
#guard DATE.groups == (3 : Int)
#guard DATE.groupindex.items == [("year", (1 : Int)), ("month", 2), ("day", 3)]
#guard ((DATE.search "due 2024-03-10").get!.groupdict.items) ==
        [("year", some "2024"), ("month", some "03"), ("day", some "10")]
#guard ((DATE.search "due 2024-03-10").get!.group (.name "year")).val == some "2024"

#guard (finditer r"\d+" "a1b22").map (fun m => m.text 0) == ["1", "22"]

end PALC.Libraries.re_test
