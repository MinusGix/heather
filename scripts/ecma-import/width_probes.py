"""Exact decimal observations of two word reads and both mixed round trips."""
from dataclasses import dataclass
from itertools import product
import re

from probe_results import Probe, bit


WIDTHS = (1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 52, 53, 54, 63, 64, 65, 127, 128, 129, 255, 256, 512, 1024, 4096)


@dataclass(frozen=True)
class Case:
    width: int
    typed: bool
    q: int
    high: bool = False
    negative: bool = False
    d: int = 0

    def value(self):
        if not self.width:
            return self.q
        half = 1 << (self.width - 1)
        n = half - 1 - self.d if self.high else self.d
        return self.q * (2 * half) + (~n if self.negative else n)

    def input(self):
        return [self.width, self.typed, str(self.value())]

    def args(self):
        return f"{self.d}, {bit(self.high)}, {bit(self.negative)}, {self.q}"

    def term(self):
        if not self.width:
            return f"reads(vm, p, JSSize::zero, {self.q})"
        k = self.width - 1
        value = f"input({k}, {self.args()})"
        if self.typed:
            return f"fixed(vm, {value})"
        return f"reads(vm, p, Restricted::mk(Succ({k}), room_{k}), {value})"


def cases():
    for n in (-129, -1, 0, 1, 128):
        yield Case(0, False, n)
    for w in WIDTHS:
        half = 1 << (w - 1)
        choices = product((False, True) if w == 64 else (False,), (-2, -1, 0, 1, 3), (False, True), (False, True), (0, 1))
        for typed, q, high, negative, d in choices:
            # Use the closest endpoint. Keep only one spelling if they coincide.
            if d < half and (d < half - 1 - d or (not high and d == half - 1 - d)):
                yield Case(w, typed, q, high, negative, d)


def observation(row):
    if (type(row) is not list or len(row) != 5 or
            any(type(t) is not str or not re.fullmatch(r"0|-?[1-9][0-9]*", t) for t in row)):
        raise ValueError("expected five canonical decimal BigInts")
    return tuple(map(int, row))


def payload(width, signed, n):
    """Write the observed integer relative to its closest endpoint.

    Use only the width and the actual result here. In particular, this
    does not know which window or cycle produced the input.
    """
    if not signed and n < 0:
        return f"NegSucc({~n})"
    if not width:
        return str(n)
    k = width - 1
    half = 1 << k
    if not (-half <= n < half if signed else 0 <= n < 2 * half):
        return str(n)
    negative = n < 0 if signed else n >= half
    x = (~n if signed else 2 * half - 1 - n) if negative else n
    high = x > half - 1 - x
    offset = half - 1 - x if high else x
    edge = f"edge({k}, {offset}, {bit(high)})"
    if signed:
        return f"as_signed({bit(negative)}, {edge})"
    return f"as_unsigned({k}, {bit(negative)}, {edge})"


def statement(case, row):
    n, s, u, su, us = row
    if n != case.value():
        raise ValueError("round trip through the input literal changed the BigInt")
    parts = [payload(case.width, i % 2 == 0, v) for i, v in enumerate((s, u, su, us))]
    if parts[:2] == parts[2:]:
        return f"answer({parts[0]}, {parts[1]})"
    return "Reads::mk(" + ", ".join(f"Some({v})" for v in parts) + ")"


def predict(case):
    n = case.value()
    modulus = 1 << case.width
    u = n % modulus
    s = u - modulus if 2 * u >= modulus else u
    return statement(case, (n, s, u, s, u))


def prelude(inputs):
    for w in sorted({case.width for case in inputs if case.width and not case.typed}):
        k = w - 1
        yield f"    theorem room_{k}: Succ({k}) < 2 ^ 53 {{ room({k}, le_of_leb(Refl())) }}"


def certificate(case):
    if not case.width:
        yield f"    {{ no_bits(vm, p, {case.q}) }}"
        return
    k = case.width - 1
    small = f"one({k}, le_of_leb(Refl()))" if case.d else f"pow_two_pos({k})"
    if case.typed:
        yield f"    {{ sample64(vm, {case.args()}, {small}) }}"
    else:
        yield f"    {{ sample(vm, p, {k}, {case.args()}, room_{k}, {small}) }}"


def difference(_case, actual):
    # Only a negative unsigned read uses the explicit constructor.
    # Its sign suffices without reducing either 4096-bit word.
    if "NegSucc(" in actual:
        return "sign_mismatch(_, _, Refl(), Refl())"
    return "by decide"


WIDTH = Probe("bigwidth", "bigwidth", "bigint_shots", "WidthProbe", "(vm: Calls<Unit>, p: NumericText::Policy)",
              certificate=certificate, prelude=prelude, difference=difference)
