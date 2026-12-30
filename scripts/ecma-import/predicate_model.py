"""Compile early returns and type tests in the Number constructor predicates.

A successful integral-Number test binds the exact mathematical integer.
That binding is the only way to lower abs(ℝ(_number_)) in this fragment.
"""
from dataclasses import dataclass
import re
from textwrap import indent

from size_steps import MAXIMUM
from source import PARAMETER, parse
from structured import require

NAMES = {
    "Number.isFinite": "is_finite",
    "Number.isNaN": "is_nan",
    "Number.isInteger": "is_integer",
    "Number.isSafeInteger": "is_safe_integer",
}
BOUND = re.compile(rf"abs\(ℝ\(({PARAMETER.pattern})\)\) ≤ {MAXIMUM}")


def mathematical_guard(line):
    text = line.lstrip().removeprefix("1. If ")
    return bool(re.fullmatch(BOUND.pattern + r", return \*(?:true|false)\*\.", text))


@dataclass(frozen=True)
class Branch:
    test: str
    yes: "bool | Branch"
    no: "bool | Branch"


def decision(steps, otherwise=None):
    """An unsuccessful test continues with the remaining statements in its scope."""
    result = otherwise
    for i, step in reversed(list(enumerate(steps))):
        if step.branch:
            require(result is not None, f"missing return after step {step.number}")
            result = Branch(step.text, decision(step.branch, result), result)
        else:
            require(i == len(steps) - 1, f"unreachable statements after step {step.number}")
            require(step.text in ("Return *true*", "Return *false*"), f"expected Boolean return at step {step.number}")
            result = step.text == "Return *true*"
    return result


def emit(tree, scope="value"):
    if type(tree) is bool:
        return str(tree).lower()
    test, yes, no = tree.test, tree.yes, tree.no
    if bound := BOUND.fullmatch(test):
        require(scope == "integer" and bound[1] == "_number_", "abs requires the bound integral Number")
        condition = f"JSNumber::in_range(z, {int(bound[2])})"
        if yes is True and no is False:
            return condition
        return f"if {condition} {{ {emit(yes, scope)} }} else {{ {emit(no, scope)} }}"
    if " is not " in test:
        yes, no = no, yes
        test = test.replace(" is not ", " is ", 1)
    # The scope records what the current branch knows about the input.
    # In particular “finite” alone is defined only on a Number.
    options = {
        ("value", "_number_ is a Number"): ("value", "Number(n)", "number"),
        ("value", "_number_ is a finite Number"): ("value", "Number(FFin(_))", "finite"),
        ("number", "_number_ is finite"): ("n", "FFin(_)", "finite"),
        ("number", "_number_ is *NaN*"): ("n", "NaN(_)", "nan"),
        ("value", "_number_ is an integral Number"): ("value.integral_number()", "Some(z)", "integer"),
    }
    require((scope, test) in options, f"unsupported {scope} guard {test!r}")
    expr, pat, extra = options[scope, test]
    success = emit(yes, extra)
    if extra == "integer" and type(yes) is bool:
        pat = "Some(_)"
    arms = f"{pat} => {success},\n_ => {emit(no, scope)},"
    return f"match {expr} {{\n" + indent(arms, "    ") + "\n}"


def operation(rule):
    tree = decision(parse(rule.bind_parameters()))
    body = indent(emit(tree), "    ")
    return f"fn Value::{NAMES[rule.name]}(value: Value) → Bool {{\n{body}\n}}"
