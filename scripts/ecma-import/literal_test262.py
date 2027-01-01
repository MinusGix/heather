"""Project the pinned literal tests to their string comparisons or early errors.

Recognize only the pinned statement shapes. Reject leftover statements.
Run the original scripts separately, including their loops, conversions,
assertions, eval and function bodies. Never normalize newlines.
"""
from collections import defaultdict
from dataclasses import replace
import re

from literal_cases import Case, Nested, controls
from shell_tests import STRING_LITERALS, inputs, modes


def token(text):
    if not re.fullmatch(r"""(?:'(?:[^'\\]|\\[\s\S])*'|"(?:[^"\\]|\\[\s\S])*")""", text):
        raise ValueError(f"expected one literal: {text!r}")
    return text


def term(text):
    if text.startswith("eval(") and text.endswith(")"):
        outer = token(text[5:-1])
        if outer not in (r'''"'\u180E'"''', r'''"'\u2028'"''', r'''"'\u2029'"'''):
            raise ValueError("unexpected nested expression")
        return Nested(outer)
    # Project only these fixed expected units. The actual String.fromCharCode
    # call and the optional string addition remain in the original script.
    match = re.fullmatch(r"""String\.fromCharCode\((0x[0-9A-F]{4}|(["'])([0-9]{1,2})\2)\)(?: \+ (["'])([0-9A-F])\4)?""",
                         text)
    if match:
        raw, _, decimal, _, tail = match.groups()
        return (int(decimal) if decimal else int(raw, 16), *map(ord, tail or ""))
    return token(text)


def arrays(body):
    match = re.fullmatch(
        r"var (unicode|hex|CharacterCode) = \[(.+)\];\nvar (character|NonEscapeCharacter) = \[(.+)\];\n"
        r"for \(var index = 0; index <= ([0-9]+); index\+\+\) \{\n  if \((.+) !== (.+)\) \{\n"
        r"    throw new Test262Error\('#' \+ \3\[index\] \+ ' '\);\n  \}\n\}", body)
    if not match:
        raise ValueError("unrecognized literal array loop")
    a, left, b, right, bound, x, y = match.groups()
    char_code = a == "CharacterCode"
    expected = f"{a}[index]"
    if char_code:
        expected = f"String.fromCharCode({expected})"
    if x != expected or y != f"{b}[index]":
        raise ValueError("unexpected literal array operands")
    xs, ys = left.split(", "), right.split(", ")
    if len(xs) != int(bound) + 1 or len(ys) != len(xs):
        raise ValueError("literal array length or loop bound changed")
    for left_item, right_item in zip(xs, ys, strict=True):
        if char_code and not re.fullmatch(r"0x[0-9A-F]{4}", left_item):
            raise ValueError("unexpected character code")
        left_value = (int(left_item, 16),) if char_code else token(left_item)
        yield left_value, token(right_item), "Equal"


CHECK = re.compile(r"if \((.+?) (!==|===) (.+?)\) \{\n  throw new Test262Error\((.+)\);\n\}")
SAME = re.compile(r"assert\.sameValue\((.+?)\);", re.S)


def assertions(body):
    if body.startswith("var "):
        yield from arrays(body)
        return
    cursor = 0
    while cursor < len(body):
        check = CHECK.match(body, cursor)
        same = SAME.match(body, cursor)
        if check:
            x, op, y, message = check.groups()
            token(message)
            yield term(x), term(y), "Equal" if op == "!==" else "Different"
            cursor = check.end()
        elif same:
            x, y, *message = same[1].split(", ")
            if message:
                label, = message
                token(label)
            yield term(x), term(y), "Equal"
            cursor = same.end()
        else:
            raise ValueError(f"unexpected assertion: {body[cursor:cursor + 72]!r}")
        if cursor < len(body) and body[cursor] != "\n":
            raise ValueError("expected a newline after the assertion")
        while cursor < len(body) and body[cursor] == "\n":
            cursor += 1


def negative(body, strict):
    if not body.startswith("$DONOTEVALUATE();\n"):
        raise ValueError("missing negative test guard")
    text = body.split("\n", 1)[1].strip()
    for start, end in (("function invalid() { ", " }"), ("(function() {\n  ", "\n});")):
        if text.startswith(start) and text.endswith(end):
            first, last, rest = text[len(start):-len(end)].split(";")
            if rest or last.strip() != '"use strict"':
                raise ValueError("unexpected directive")
            return Case(strict, "prologue", token(first), token(last.strip()))
    raw = text.removesuffix(";")
    # These deliberately malformed tokens can have an extra quote or
    # an unterminated escape. No other trailing source is accepted.
    if (len(raw) < 2 or raw[0] not in "'\"" or raw[-1] != raw[0]
            or (raw[1:-1] != raw[0] and not re.fullmatch(r"[\\a-zA-Z0-9_{}\n]+", raw[1:-1]))):
        raise ValueError(f"unrecognized negative test: {text!r}")
    return Case(strict, "observe", raw)


def project(source):
    head, body = source.split("---*/")
    body = re.sub(r"^//[^\n]*\n", "", body, flags=re.M).strip()
    if not body:
        raise ValueError("no literal test body")
    for strict in modes(source):
        if "negative:" in head:
            if "negative:\n  phase: parse\n  type: SyntaxError\n" not in head:
                raise ValueError("expected an early error")
            yield negative(body, strict), "SyntaxError"
        else:
            for x, y, expected in assertions(body):
                yield Case(strict, "compare", x, y), expected


def projected(root):
    _, tests = inputs(root, STRING_LITERALS)
    for name, source in tests.items():
        numbers = defaultdict(int)
        for case, expected in project(source):
            numbers[case.strict] += 1
            mode = "strict" if case.strict else "sloppy"
            yield case, expected, f"{name}/{mode}/{numbers[case.strict]}"
        if set(numbers) != set(modes(source)):
            raise ValueError(f"missing literal assertion in {name}")


def cases(root=None):
    """Keep the source of every repeated assertion, including across files."""
    expected = {}
    locations = defaultdict(list)

    def add(case, result, origin):
        if expected.setdefault(case, result) != result:
            raise ValueError(f"conflicting expectations at {origin} for {case}")
        locations[case].append(origin)

    for case, result in controls():
        add(case, result, "boundary")
    if root:
        for case, result, origin in projected(root):
            add(case, result, origin)
    return {replace(case, origins=tuple(locations[case])): result for case, result in expected.items()}
