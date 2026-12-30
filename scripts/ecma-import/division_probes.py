"""Probe exact / and % results around powers of two, with both operand signs."""
from dataclasses import dataclass
from itertools import product
import re

from probe_results import Probe, bit


WIDTHS = (7, 8, 15, 16, 30, 31, 32, 33, 52, 53, 54, 62, 63, 64, 65,
          127, 128, 129, 255, 256, 511, 512, 1023, 1024, 2048, 4096)
ERRORS = ("RangeError", "TypeError")


def natural(n):
    """Write a magnitude near a power of two without a giant literal."""
    if n < 0:
        raise ValueError("expected a nonnegative magnitude")
    if n < 256:
        return str(n)
    k = n.bit_length() - 1
    for p in (k, k + 1):
        offset = n - (1 << p)
        if abs(offset) <= 2:
            return f"2 ^ {p}" + (f" {'+' if offset > 0 else '-'} {abs(offset)}" if offset else "")
    return str(n)


def integer(z):
    return f"Int::of_sign({bit(z < 0)}, {natural(abs(z))})"


@dataclass(frozen=True)
class Case:
    a: bool
    b: bool
    q: int
    r: int
    gap: int | None

    def operands(self):
        if self.gap is None:
            return (-self.q if self.a else self.q), 0
        d = self.r + self.gap + 1
        x = self.q * d + self.r
        return (-x if self.a else x), (-d if self.b else d)

    def input(self):
        return list(map(str, self.operands()))

    def args(self):
        if self.gap is None:
            return integer(self.operands()[0])
        return ", ".join([bit(self.a), bit(self.b), natural(self.q), natural(self.r), natural(self.gap)])

    def __str__(self):
        return ("zero" if self.gap is None else "sample") + f"({self.args()})"

    def term(self):
        if self.gap is None:
            return f"observe(base, {self.args()}, 0)"
        tail = f"{natural(self.r)}, {natural(self.gap)}"
        x = f"numerator({bit(self.a)}, {natural(self.q)}, {tail})"
        y = f"denominator({bit(self.b)}, {tail})"
        return f"observe(base, {x}, {y})"


def magnitudes():
    yield from product((0, 1, 2, 3, 7), range(3), range(3))
    for width in WIDTHS:
        b = 1 << width
        h = 1 << (width // 2)
        # r is one below the divisor when gap = 0. Vary the dividend
        # across a multiple as well as around a machine word boundary.
        yield from ((b - 1, 1, 0), (b + 1, 1, 1), (b, 0, b - 1),
                    (b - 1, b - 2, 0), (b + 1, b, 0), (1, b - 1, 0),
                    (0, b - 1, 0), (b - 1, 0, 0), (h + 1, h - 1, b - 1))


def cases():
    for x in (0, 1, 7, (1 << 64) - 1, (1 << 4096) + 1):
        for negative in (False, True) if x else (False,):
            yield Case(negative, False, x, 0, None)
    for q, r, gap in magnitudes():
        for a, b in product((False, True), repeat=2):
            if not a or q or r:
                yield Case(a, b, q, r, gap)


def observation(row):
    if type(row) is not list or len(row) != 4:
        raise ValueError("expected both operands and both division results")
    for i, item in enumerate(row):
        if type(item) is not str or not (re.fullmatch(r"0|-?[1-9][0-9]*", item) or (i >= 2 and item in ERRORS)):
            raise ValueError("expected canonical BigInt decimal or error class")
    return tuple(row)


def statement(case, row):
    if list(row[:2]) != case.input():
        raise ValueError("engine changed a division operand on round trip")

    def outcome(text):
        return f"Threw(Some({text}))" if text in ERRORS else f"Returned({integer(int(text))})"

    return f"Answer::mk({outcome(row[2])}, {outcome(row[3])})"


def predict(case):
    x, y = case.operands()
    if not y:
        return statement(case, [*case.input(), "RangeError", "RangeError"])
    q = abs(x) // abs(y)
    if (x < 0) != (y < 0):
        q = -q
    return statement(case, [*case.input(), str(q), str(x - q * y)])


def certificate(case):
    law = "zero" if case.gap is None else "sample"
    yield f"    {{ {law}(base, {case.args()}) }}"


DIVISION = Probe("bigdivision", "bigdivision", "bigint_division_probe", "DivisionProbe",
                 "(base: PropertyOps<Option<Allocation>>)", certificate=certificate)
