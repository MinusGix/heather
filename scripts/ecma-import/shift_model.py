"""Lower the two BigInt shifts, keeping mathematical floor distinct from /."""
import re

from arithmetic_model import expression
from partial_arithmetic import TEST
from source import PARAMETER, parse
from structured import require


VAR = PARAMETER.pattern
FLOOR = re.compile(rf"ℤ\(floor\(ℝ\(({VAR})\) / 2<sup>-ℝ\(({VAR})\)</sup>\)\)")
SCALE = re.compile(rf"({VAR}) × \*2\*<sub>ℤ</sub><sup>({VAR})</sup>")
SHIFT = re.compile(r"BigInt::leftShift\(([^,]+), ([^,]+)\)")


def mathematical_shift(line):
    text = line.lstrip().removeprefix("1. ")
    return text.startswith("Return ") and text.endswith(".") and FLOOR.fullmatch(text[7:-1])


def returned(step):
    require(not step.branch and step.text.startswith("Return "), "expected BigInt shift result")
    return step.text[7:]


def operation(rule):
    names = {source: target.strip("_") for source, target in rule.parameters}
    params = ", ".join(names.values())
    if rule.name == "BigInt::signedRightShift":
        step, = parse(rule)
        call = SHIFT.fullmatch(returned(step))
        require(call, "expected a BigInt left shift")
        args = ", ".join(expression(text, names) for text in call.groups())
        return f"fn JSBigInt::signed_right_shift({params}: ℤ) → ℤ {{ JSBigInt::left_shift({args}) }}"

    branch, last = parse(rule)
    test = TEST.fullmatch(branch.text)
    require(test and test[2] == "&lt;" and test[1] in names, "expected a negative shift test")
    negative, = branch.branch
    down = FLOOR.fullmatch(returned(negative))
    up = SCALE.fullmatch(returned(last))
    require(down and up and test[1] == down[2] == up[2], "expected guarded powers of two")
    require(down[1] in names and up[1] in names, "unbound shift operand")
    k = names[test[1]]
    return f"""fn JSBigInt::left_shift({params}: ℤ) → ℤ {{
    if {k} < 0 {{
        {names[down[1]]} / OfNat(2 ^ (-{k}).nat_abs())
    }} else {{
        {names[up[1]]} * OfNat(2 ^ {k}.nat_abs())
    }}
}}"""
