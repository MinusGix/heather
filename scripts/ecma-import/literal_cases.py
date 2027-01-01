"""Closed string-literal fixtures. Preserve source characters separately from UTF-16 results."""
from dataclasses import dataclass, field
import json

from probe_results import bit


@dataclass(frozen=True)
class Nested:
    """Only eval of a string literal whose value is itself a literal."""
    outer: str


Operand = str | Nested | tuple[int, ...]


def check_units(xs):
    if not isinstance(xs, (tuple, list)) or any(type(n) is not int or not 0 <= n <= 65535 for n in xs):
        raise ValueError(f"invalid UTF-16 units {xs!r}")


def units(xs):
    check_units(xs)
    return f"Units({list(xs)})"


def quote(text):
    return json.dumps(text, ensure_ascii=False)


def operand(x):
    if isinstance(x, str):
        return f"Token({quote(x)})"
    if isinstance(x, Nested):
        return f"Nested({quote(x.outer)})"
    check_units(x)
    return f"Expected({list(x)})"


def entry(x):
    if isinstance(x, Nested):
        return {"eval": x.outer}
    return x


@dataclass(frozen=True)
class Case:
    strict: bool
    kind: str
    left: Operand
    right: Operand | None = None
    origins: tuple[str, ...] = field(default=(), compare=False)

    def term(self):
        flag = bit(self.strict)
        if self.kind == "compare":
            return f"compare({flag}, {operand(self.left)}, {operand(self.right)})"
        if self.kind == "prologue":
            return f"prologue({flag}, {quote(self.left)}, {quote(self.right)})"
        if self.kind == "observe":
            return f"observe({flag}, {quote(self.left)})"
        if self.kind == "raw":
            check_units(self.left)
            # Decide small numeral bounds directly. Arithmetic certificates
            # cost less near the far end of the UTF-16 range.
            items = ", ".join(f"StringLiteral::unit({n}, by decide)" if n < 0x4000
                              else f"StringLiteral::unit({n})" for n in self.left)
            return f"raw({flag}, [{items}])"
        raise ValueError(f"invalid case {self!r}")

    def input(self):
        return [self.strict, self.kind, entry(self.left), entry(self.right)]

    def __str__(self):
        # Single line even for CR, LF, LS and PS in the actual source.
        return " ".join((*self.origins, json.dumps(self.input())))

    def proposal(self, row):
        if row == ["syntax"]:
            return "SyntaxError"
        if self.kind == "prologue" and row == ["compiled"]:
            return "Compiled"
        if self.kind == "compare":
            if row == ["equal"]:
                return "Equal"
            if row == ["different"]:
                return "Different"
        if (self.kind in ("observe", "raw") and isinstance(row, list) and len(row) == 2
                and row[0] == "units" and isinstance(row[1], list)):
            return units(row[1])
        raise ValueError(f"invalid answer for {self}: {row!r}")


def controls():
    """Boundary values and negative controls outside the pinned examples."""
    simple = {"'": 39, '"': 34, "\\": 92, "b": 8, "f": 12, "n": 10, "r": 13, "t": 9, "v": 11}
    octal = {"00": [0], "07": [7], "08": [0, 56], "09": [0, 57], "008": [0, 56],
             "17": [15], "378": [31, 56], "377": [255], "400": [32, 48], "777": [63, 55],
             "1": [1], "8": [56], "9": [57]}
    positive = {
        "": [], "a": [97], "\t": [9], "\u2028": [8232], "\u2029": [8233],
        r"\0": [0], r"\0a": [0, 97], r"\x00F": [0, 70], r"\u0041F": [65, 70],
        r"\q": [113], r"\Ж": [1046], r"\_": [95], r"\u{0}": [0], r"\u{000000000061}": [97],
        r"\uD800": [0xd800], r"\uDFFF": [0xdfff], r"\u{D800}": [0xd800],
        r"\u{DFFF}": [0xdfff], r"\u{ffff}": [65535], r"\uD801\uDC00": [0xd801, 0xdc00],
        "\\uD800\\\n\\uDC00": [0xd800, 0xdc00], r"\u{10000}": [0xd800, 0xdc00],
        r"\u{1F639}": [0xd83d, 0xde39], r"\u{10ffff}": [0xdbff, 0xdfff],
    }
    negative = ("\n", "\r", "\r\n", "\\", r"\x", r"\x0", r"\xG0", r"\u000", r"\u{}",
                r"\u{0_0}", r"\u{+1}", r"\u{110000}", r"\u{000110000}", r"\u{1000000}", r"\u{abc")
    for q in ("'", '"'):
        for strict in (False, True):
            for text, xs in positive.items():
                yield Case(strict, "observe", q + text + q), units(xs)
            for escape, n in simple.items():
                yield Case(strict, "observe", q + "\\" + escape + q), units([n])
            for escape, xs in octal.items():
                yield Case(strict, "observe", q + "\\" + escape + q), "SyntaxError" if strict else units(xs)
            for line in ("\n", "\r", "\r\n", "\u2028", "\u2029"):
                yield Case(strict, "observe", q + "a\\" + line + "b" + q), units([97, 98])
            for text in (*negative, q, q + q):
                yield Case(strict, "observe", q + text + q), "SyntaxError"
            for escape in ("0", "00", "08", "7", "8", "9"):
                for later in ("use strict", r"use\x20strict"):
                    case = Case(strict, "prologue", q + "\\" + escape + q, q + later + q)
                    bad = escape != "0" and (strict or later == "use strict")
                    yield case, "SyntaxError" if bad else "Compiled"
    for strict in (False, True):
        for xs in ((), (0,), (0xd800,), (0xdfff,), (0xd800, 0xdc00), (0xdbff, 0xdfff),
                   (0xdc00, 0xd800), (0xd800, 97, 0xdc00), (8232, 8233), (0xd83d, 0xde39)):
            yield Case(strict, "raw", xs), units(xs)
