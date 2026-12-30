"""Exact binary64 neighbors of all byte midpoints, with signed zero retained."""
from dataclasses import dataclass
from fractions import Fraction
import math
import re
import struct

from probe_results import Probe, bit

SIDES = {-1: "BelowHalf", 0: "AtHalf", 1: "AboveHalf"}
SPECIAL = {"-0": "NegativeZero", "Infinity": "Infinite(false)", "-Infinity": "Infinite(true)", "NaN": "NotANumber"}


@dataclass(frozen=True)
class Case:
    kind: str
    negative: bool = False
    i: int = 0
    side: int = 0

    def input(self):
        if self.kind == "half":
            if self.side not in SIDES or not 0 <= self.i <= 255:
                raise ValueError("expected a byte and its side of the midpoint")
            # The predecessor of 0.5 lies in the next smaller binade.
            e = 0 if self.i == 0 and self.side < 0 else (2 * self.i + 1).bit_length()
        else:
            if self.side or not 0 <= self.i <= 256 or self.i and self.kind != "integer":
                raise ValueError("invalid non-midpoint input")
            e = 0
        return [self.kind, self.negative, self.i, e, self.side]

    def value(self):
        if self.kind == "half":
            value = self.i + 0.5
            if self.side:
                value = math.nextafter(value, math.copysign(math.inf, self.side))
        else:
            value = {"zero": 0., "integer": float(self.i), "nan": math.nan, "infinity": math.inf,
                     "tiny": math.nextafter(0., 1.)}[self.kind]
        return -value if self.negative else value

    def key(self):
        return "NaN" if self.kind == "nan" else struct.pack(">d", self.value()).hex()

    def arguments(self):
        sign = bit(self.negative)
        return f"{sign}, {self.i}, {self.input()[3]}, {SIDES[self.side]}, le_of_leb(Refl()), Refl()"

    def term(self):
        s = bit(self.negative)
        if self.kind == "half":
            x = f"probe({self.arguments()})"
        else:
            x = {"integer": f"SafeInteger::from_integer(Int::of_sign({s}, {self.i}))",
                 "zero": f"JSNumber::zero({s})", "tiny": f"tiny({s})", "nan": "JSNumber::nan",
                 "infinity": f"Inf({s}, ())"}[self.kind]
        return f"observe({x})"


def cases():
    yield Case("nan")
    for negative in (False, True):
        for kind in ("infinity", "zero", "tiny"):
            yield Case(kind, negative)
        for i in (1, 2, 127, 128, 254, 255, 256):
            yield Case("integer", negative, i)
        for i in range(256):
            for side in SIDES:
                yield Case("half", negative, i, side)


def observation(row):
    if type(row) is not list or len(row) != 7 or not all(type(v) is str for v in row):
        raise ValueError("expected bits and six exact readings")
    if not re.fullmatch("NaN|[0-9a-f]{16}", row[0]):
        raise ValueError("expected a binary64 input")
    for value in row[1:]:
        if value not in SPECIAL and not re.fullmatch(r"0|-?[1-9][0-9]{0,2}", value):
            raise ValueError("expected an exact signed integer, NaN or infinity")
    return tuple(row)


def statement(case, row):
    if row[0] != case.key():
        raise ValueError(f"engine used the wrong input for {case}")
    return "Answer::mk(" + ", ".join(SPECIAL.get(v, f"Whole({v})") for v in row[1:]) + ")"


def expected(case):
    x = case.value()
    if not math.isfinite(x):
        v = "NaN" if math.isnan(x) else "-Infinity" if x < 0 else "Infinity"
        results = [v] * 4 + ["255" if x > 0 else "0"] * 2
    else:
        q = Fraction.from_float(x)
        nearest = math.floor(q + Fraction(1, 2))

        def show(z):
            return "-0" if not z and case.negative else str(z)

        def clamp(z):
            return str(max(0, min(255, z)))

        results = [show(z) for z in (math.floor(q), math.ceil(q), math.trunc(q), nearest)]
        results += [clamp(round(q)), clamp(nearest)]
    return observation([case.key(), *results])


def predict(case):
    return statement(case, expected(case))


def certificate(case):
    s = bit(case.negative)
    if case.kind == "half":
        proof = f"verify({case.arguments()})"
    else:
        proof = {"zero": f"zeros({s})", "tiny": f"least_answer({s})", "nan": "nan", "infinity": f"infinity({s})",
                 "integer": f"integer({s}, {case.i}, le_of_leb(Refl()))"}[case.kind]
    yield f"    {{ {proof} }}"


ROUNDING = Probe("rounding_trials", "mathround", "rounding_special", "MathTrial", certificate=certificate)
