"""BigInt methods with exceptional exits and exact mathematical division.

Local names are resolved before rendering. In particular, Heather's total
reciprocal and a natural exponent are usable only on guarded paths.
"""
import re

from arithmetic_model import expression
from source import PARAMETER, parse
from structured import require


NAMES = {"divide": "divide", "remainder": "remainder", "exponentiate": "exponentiate",
         "unsignedRightShift": "unsigned_right_shift"}
VAR = PARAMETER.pattern
RATIO = re.compile(rf"ℝ\(({VAR})\) / ℝ\(({VAR})\)")
TRUNC = re.compile(rf"ℤ\(truncate\(({VAR})\)\)")
POWER = re.compile(rf"({VAR}) raised to the power ({VAR})")
TEST = re.compile(rf"({VAR}) (=|&lt;) \*0\*<sub>ℤ</sub>")


def binding(expr, lookup):
    """Return the kind and operands of a let initializer for the call checker."""
    if match := RATIO.fullmatch(expr):
        require(all(lookup(arg) == "BigInt" for arg in match.groups()), "expected BigInt operands")
        return "Rational", match.groups()
    if match := TRUNC.fullmatch(expr):
        require(lookup(match[1]) == "Rational", "expected a mathematical quotient")
        return "BigInt", match.groups()
    raise ValueError(f"unsupported mathematical expression {expr!r}")


def operation(rule):
    op = NAMES[rule.name.removeprefix("BigInt::")]
    ints = {name: local.strip("_") for name, local in rule.parameters}
    params = ", ".join(ints.values())
    result = "Empty" if rule.header.endswith("): a throw completion") else "ℤ"
    fractions = {}
    excluded = set()
    arguments = len(ints)

    def kind(name):
        if name in ints:
            return "BigInt"
        if name in fractions:
            return "Rational"
        raise ValueError(f"unbound mathematical variable {name!r}")

    def value(text):
        if m := TRUNC.fullmatch(text):
            require(kind(m[1]) == "Rational", "expected a mathematical quotient")
            return f"JSIndex::truncate({fractions[m[1]]})"
        if m := POWER.fullmatch(text):
            require(kind(m[1]) == kind(m[2]) == "BigInt", "expected BigInt operands")
            require((m[2], "&lt;") in excluded, "negative exponent not excluded")
            return f"{ints[m[1]]} ^ {ints[m[2]]}.nat_abs()"
        return expression(text, ints)

    def exit_step(step):
        require(not step.branch, "expected a terminal arithmetic step")
        if m := re.fullmatch(r"Throw a \*(RangeError|TypeError)\* exception", step.text):
            return f"ops.error({m[1]})"
        require(result != "Empty" and step.text.startswith("Return "), "expected a BigInt exit")
        return f"Eval::pure({value(step.text[7:])})"

    def lines(steps, depth):
        pad = "    " * depth
        first, *rest = steps
        if not rest:
            yield pad + exit_step(first)
        elif first.branch:
            require(len(first.branch) == 1, "expected an abrupt or returning guard")
            tests = []
            for clause in first.text.split(" and "):
                m = TEST.fullmatch(clause)
                require(m and kind(m[1]) == "BigInt", f"expected a BigInt zero test in {clause!r}")
                comparison = "==" if m[2] == "=" else "<"
                tests.append(f"{ints[m[1]]} {comparison} 0")
            yield pad + "if " + " && ".join(tests) + " {"
            yield pad + "    " + exit_step(first.branch[0])
            yield pad + "} else {"
            if len(tests) == 1:
                excluded.add(m.groups())
            yield from lines(rest, depth + 1)
            yield pad + "}"
        else:
            let = re.fullmatch(rf"Let ({VAR}) be (.+)", first.text)
            require(let and let[1] not in ints and let[1] not in fractions, "expected a fresh arithmetic binding")
            ty, args = binding(let[2], kind)
            if ty == "Rational":
                a, b = args
                require((b, "=") in excluded, "zero divisor not excluded")
                rhs = f"Rat::of_int({ints[a]}) * Rat::of_int({ints[b]}).recip()"
                local = fractions[let[1]] = "quotient" if not fractions else f"quotient{len(fractions)}"
            else:
                rhs = value(let[2])
                local = ints[let[1]] = "q" if len(ints) == arguments else f"q{len(ints) - arguments}"
            yield pad + f"let {local} := {rhs};"
            yield from lines(rest, depth)

    body = "\n".join(lines(parse(rule), 1))
    return f"fn JSBigInt::{op}<S>(ops: PropertyOps<S>, {params}: ℤ) → Eval<S, {result}> {{\n{body}\n}}"


def mathematical_step(line):
    """Recognize a complete mathematical step without hiding any calls."""
    text = line.lstrip().removeprefix("1. ")
    match = re.fullmatch(rf"(?:Return|Let {VAR} be) (.+)\.", text)
    if not match:
        return False
    expr = match[1]
    if TRUNC.fullmatch(expr):
        return True
    if "(" in expr:
        try:
            expression(expr, {name: name for name in PARAMETER.findall(expr)})
        except ValueError:
            return False
        return True
    return False
