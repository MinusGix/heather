"""Shared expression grammar for UTF-16 arithmetic and indexing.

Grouping parentheses and the mathematical floor function are not abstract
operation calls. Exempt only these complete expressions from call discovery.
"""
import re

from source import PARAMETER

VAR = PARAMETER.pattern
HEX = r"0x[0-9A-F]+"
UNIT = "the code unit whose numeric value is "
HIGH = re.compile(rf"{UNIT}floor\(\(({VAR}) - ({HEX})\) / ({HEX})\) \+ ({HEX})")
LOW = re.compile(rf"{UNIT}\(\(({VAR}) - ({HEX})\) modulo ({HEX})\) \+ ({HEX})")
PAIR = re.compile(rf"\(({VAR}) - ({HEX})\) × ({HEX}) \+ \(({VAR}) - ({HEX})\) \+ ({HEX})")
UNIT_AT = re.compile(rf"the code unit at index ({VAR})( \+ 1)? within ({VAR})")
NUMERIC = re.compile(rf"the code point whose numeric value is the numeric value of ({VAR})")
APPEND = re.compile(rf"the string-concatenation of ({VAR}) and (.+)")
REPLACEMENT = re.compile(rf"({HEX}) \(REPLACEMENT CHARACTER\)")
BOUND = re.compile(rf"({VAR}) ≥ 0 and \1 &lt; ({VAR})")
FINAL = re.compile(rf"({VAR}) is a trailing surrogate or ({VAR}) \+ 1 = ({VAR})")
INCREMENT = re.compile(rf"({VAR}) \+ ({VAR})\.\[\[CodeUnitCount\]\]")


def math_only(line):
    text = line.lstrip().removeprefix("1. ")
    if let := re.fullmatch(rf"Let {VAR} be (.+)\.", text):
        text = let[1]
    if any(pattern.fullmatch(text) for pattern in (HIGH, LOW, PAIR)):
        return True
    if update := re.fullmatch(rf"Set {VAR} to (.+)\.", text):
        text = update[1]
    return bool((append := APPEND.fullmatch(text)) and REPLACEMENT.fullmatch(append[2]))
