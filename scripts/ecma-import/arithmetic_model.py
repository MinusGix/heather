"""Lower expressions in BigInt numeric methods, with a closed operator table.

Only BigInt parameters and explicitly tagged literals are admitted here.
Real-valued / and mathematical exponents require different semantics.
"""
from dataclasses import dataclass
import re

from source import PARAMETER, parse
from structured import require


NAMES = {"unaryMinus": "unary_minus", "bitwiseNOT": "bitwise_not", "multiply": "multiply",
         "add": "add", "subtract": "subtract"}
LITERAL = r"\*(0|[1-9][0-9]*)\*<sub>ℤ</sub>"
TOKEN = re.compile(rf"{PARAMETER.pattern}|{LITERAL}|[-()+×]")
BINARY = {"+": ("+", 1), "-": ("-", 1), "×": ("*", 2)}


@dataclass(frozen=True)
class Term:
    code: str
    priority: int

    def group(self, minimum):
        return f"({self.code})" if self.priority < minimum else self.code


def expression(text, names):
    """Read all tokens. Resolve binders before emitting any Heather names."""
    tokens = []
    i = 0
    while i < len(text):
        if text[i] == " ":
            i += 1
            continue
        token = TOKEN.match(text, i)
        require(token, f"expected BigInt arithmetic near {text[i:]!r}")
        tokens.append(token[0])
        i = token.end()
    tokens.reverse()

    def read(minimum):
        require(tokens, "missing BigInt operand")
        word = tokens.pop()
        if word in names:
            left = Term(names[word], 4)
        elif literal := re.fullmatch(LITERAL, word):
            left = Term(literal[1], 4)
        elif word == "-":
            left = Term("-" + read(3).group(4), 3)
        elif word == "(":
            left = read(0)
            require(tokens and tokens.pop() == ")", "missing closing parenthesis")
        else:
            raise ValueError(f"unknown BigInt operand {word!r}")
        while tokens and tokens[-1] in BINARY:
            op, priority = BINARY[tokens[-1]]
            if priority < minimum:
                break
            tokens.pop()
            right = read(priority + 1)
            left = Term(f"{left.group(priority)} {op} {right.group(priority + 1)}", priority)
        return left

    term = read(0)
    require(not tokens, f"unconsumed BigInt tokens in {text!r}")
    return term.code


def operation(rule):
    method = NAMES[rule.name.removeprefix("BigInt::")]
    names = {original: canonical.strip("_") for original, canonical in rule.parameters}

    def result(step):
        require(not step.branch and step.text.startswith("Return "), "expected BigInt return")
        return expression(step.text.removeprefix("Return "), names)

    *guards, final = parse(rule)
    body = result(final)
    for guard in reversed(guards):
        require(len(guard.branch) == 1 and guard.text.count(" = ") == 1, "expected BigInt equality guard")
        lhs, rhs = (expression(s, names) for s in guard.text.split(" = "))
        body = f"if {lhs} == {rhs} {{ {result(guard.branch[0])} }} else {{ {body} }}"
    params = ", ".join(names.values())
    return f"fn JSBigInt::{method}({params}: ℤ) → ℤ {{ {body} }}"
