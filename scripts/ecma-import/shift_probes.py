"""Witness << and >> with reversed counts and the TypeError for >>>."""
from dataclasses import dataclass
from itertools import product
import re

from division_probes import ERRORS, WIDTHS, integer, natural
from probe_results import Probe, bit


@dataclass(frozen=True)
class Up:
    x: int
    k: int

    def input(self):
        return [str(self.x), str(self.k)]

    def args(self):
        return f"{integer(self.x)}, {natural(self.k)}"

    def term(self):
        return f"observe(base, {integer(self.x)}, OfNat({natural(self.k)}))"

    def __str__(self):
        return f"up({self.args()})"


@dataclass(frozen=True)
class Down:
    negative: bool
    q: int
    edge: bool
    j: int
    gap: int

    @property
    def k(self):
        return self.j + self.gap + int(not self.edge)

    @property
    def x(self):
        # For very large counts only exercise sign extension. Avoid
        # constructing a giant intermediate word, even in the driver.
        if self.q and self.k > 4096:
            raise ValueError("expected sign extension for a large count")
        high = self.q << self.k if self.q else 0
        magnitude = high + (1 << self.j) - int(self.edge)
        return ~magnitude if self.negative else magnitude

    def input(self):
        return [str(self.x), str(-self.k)]

    def tail(self):
        return f"{bit(self.edge)}, {natural(self.j)}, {natural(self.gap)}"

    def args(self):
        return f"{bit(self.negative)}, {natural(self.q)}, {self.tail()}"

    def term(self):
        return f"observe(base, operand({self.args()}), -OfNat(count({self.tail()})))"

    def __str__(self):
        return f"down({self.args()})"


def candidates():
    for k in (0, 1, 2, 3, *WIDTHS):
        b = 1 << k
        for x in (0, 1, 7, b - 1, b, b + 1):
            yield Up(x, k)
            yield Up(-x, k)
        if k:
            for negative, q in product((False, True), (0, 1, 3, b - 1, b)):
                # Low k bits are zero, one, the high bit, or all ones.
                yield Down(negative, q, True, 0, k)
                yield Down(negative, q, False, 0, k - 1)
                yield Down(negative, q, False, k - 1, 0)
                yield Down(negative, q, True, k, 0)
    # Counts beyond hardware widths, safe integers and 64-bit indices.
    # Only shift towards the sign bit here, never grow an enormous result.
    for w, delta, neg, j in product((31, 32, 53, 63, 64, 128, 256), (-1, 0, 1), (False, True), (0, 1, 64)):
        yield Down(neg, 0, True, j, (1 << w) + delta - j)


def cases():
    seen = set()
    for case in candidates():
        operands = tuple(case.input())
        if operands not in seen:
            seen.add(operands)
            yield case


def observation(row):
    if type(row) is not list or len(row) != 5:
        raise ValueError("expected two operands and three shift results")
    for i, item in enumerate(row):
        if type(item) is not str or not (re.fullmatch(r"0|-?[1-9][0-9]*", item) or (i >= 2 and item in ERRORS)):
            raise ValueError("expected canonical BigInt decimal or error class")
    return tuple(row)


def value(case, text):
    if text in ERRORS:
        return f"Raised(Some({text}))"
    z = int(text)
    if isinstance(case, Down):
        term = f"signed({bit(z < 0)}, {natural(~z if z < 0 else z)})"
    elif z % (1 << case.k) == 0:
        # Factor the observed integer exactly, including for an incorrect
        # answer. Do not use the input value to fill in the result.
        term = f"{integer(z >> case.k)} * OfNat(2 ^ ({natural(case.k)}))"
    else:
        term = integer(z)
    return f"Got({term})"


def statement(case, row):
    if list(row[:2]) != case.input():
        raise ValueError("engine changed a shift operand on round trip")
    return "Answer::mk(" + ", ".join(value(case, z) for z in row[2:]) + ")"


def predict(case):
    result = str(case.x >> case.k if isinstance(case, Down) else case.x << case.k)
    return statement(case, [*case.input(), result, result, "TypeError"])


def certificate(case):
    law = "down" if isinstance(case, Down) else "up"
    yield f"    {{ {law}(base, {case.args()}) }}"


SHIFTS = Probe("bigshift", "bigshift", "bigint_shift_probe", "ShiftProbe",
               "(base: PropertyOps<Option<Allocation>>)", certificate=certificate)
