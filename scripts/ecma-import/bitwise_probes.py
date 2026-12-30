"""Compare unbounded &, | and ^ using a shared partition of the bit positions."""
from dataclasses import dataclass
from itertools import product
import re

from division_probes import WIDTHS
from probe_results import Probe, bit


def changes(values):
    """Partition at every position where one of the signs or digits changes."""
    cuts = 0
    for value in values:
        cuts |= value ^ (value >> 1)
    offset = 0
    while cuts:
        end = (cuts & -cuts).bit_length()
        yield offset, end - offset
        offset = end
        cuts &= cuts - 1


def at(value, i):
    return bit(bool((value >> i) & 1))


def number(x, y, value):
    # Preserve all observed bits, including a new transition that
    # neither operand contains. Correct results need no extra fields.
    term = f"-BitLoop::weight({bit(value < 0)})"
    for i, k in reversed(list(changes((x, y, value)))):
        term = f"BitLoop::fill({k}, {at(value, i)}, {term})"
    return term


@dataclass(frozen=True)
class Case:
    x: int
    y: int

    def input(self):
        return [str(self.x), str(self.y)]

    def pattern(self):
        term = f"Signs({bit(self.x < 0)}, {bit(self.y < 0)})"
        for i, k in reversed(list(changes((self.x, self.y)))):
            term = f"Field({k}, {at(self.x, i)}, {at(self.y, i)}, {term})"
        return term

    def term(self):
        return f"observe({self.pattern()})"

    def __str__(self):
        return self.pattern()


def cases():
    pairs = dict.fromkeys(product(range(-8, 8), repeat=2))
    for w in WIDTHS:
        p = 1 << w
        h = 1 << (w // 2)
        for x, y in [(p, p - 1), (p, -p), (p, -p - 1), (-p, -p - 1), (p + 1, p),
                     (p + 1, -p - 1), (-p + 1, -p), (p - 1, -p), (p - 1, p - 2),
                     (p + h, h + 1), (-p + h, -h), (-p - h, h - 1), (p + h, -p + h)]:
            pairs[x, y] = pairs[y, x] = None
    for x, y in pairs:
        yield Case(x, y)


def observation(row):
    if type(row) is not list or len(row) != 5:
        raise ValueError("expected two operands and three bitwise results")
    if not all(type(s) is str and re.fullmatch(r"0|-?[1-9][0-9]*", s) for s in row):
        raise ValueError("expected a canonical BigInt decimal")
    return tuple(row)


def statement(case, row):
    if list(row[:2]) != case.input():
        raise ValueError("engine changed a bitwise operand on round trip")
    return "Answer::mk(" + ", ".join(number(case.x, case.y, int(z)) for z in row[2:]) + ")"


def predict(case):
    x, y = case.x, case.y
    return statement(case, [*case.input(), str(x & y), str(x | y), str(x ^ y)])


def certificate(case):
    yield f"    {{ sample({case.pattern()}) }}"


BITWISE = Probe("biglogic", "biglogic", "bigint_bitwise_probe", "LogicProbe", certificate=certificate)
