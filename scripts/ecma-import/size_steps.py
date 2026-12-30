"""Grammar shared by the length reader, call discovery and branch analysis."""
import re

from source import PARAMETER

VAR = PARAMETER.pattern
MAXIMUM = r"2<sup>([1-9][0-9]*)</sup> - 1"
LIMIT = re.compile(rf"𝔽\(min\(({VAR}), {MAXIMUM}\)\)")
RANGE = re.compile(rf"({VAR}) is not in the inclusive interval from 0 to {MAXIMUM}")
NUMBER = re.compile(rf"𝔽\(({VAR})\)")
COUNT = re.compile(rf"floor\(\(({VAR}) - ({VAR})\) / ({VAR})\)")
REAL = re.compile(r"ℝ\((.+)\)")


def mathematical_return(line):
    text = line.lstrip().removeprefix("1. ")
    return (text.startswith("Return ") and text.endswith(".")
            and (LIMIT.fullmatch(text[7:-1]) or COUNT.fullmatch(text[7:-1])))
