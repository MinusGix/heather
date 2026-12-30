"""Signed integer inputs around the changes in binary64 spacing and overflow."""
from dataclasses import dataclass

from probe_results import Probe, bit


B = 1 << 53
POWER = 1 << 1024
LARGEST = POWER - (1 << 971)
LIMIT = POWER - (1 << 970)
START = {
    "SmallInputs": 0,
    "ExactEnd": B - 16,
    "FirstGap": B,
    "LastGap": 2 * B - 16,
    "WideGrid": 2 * B,
    "NearMax": LARGEST - 16,
    "PastMax": LARGEST,
    "BeforeTie": LIMIT - 16,
    "AtTie": LIMIT,
    "NextPower": POWER,
}


@dataclass(frozen=True)
class Case:
    window: str
    k: int
    r: int
    negative: bool

    def magnitude(self):
        return START[self.window] + 4 * self.k + self.r

    def input(self):
        # JSON numbers would silently round these before the test.
        return str(-self.magnitude() if self.negative else self.magnitude())

    def term(self):
        return f"observe(signed({bit(self.negative)}, magnitude({self.window}, {self.k}, {self.r})))"


def cases():
    for window, start in START.items():
        for d in range(16):
            for negative in (False, True):
                if start + d or not negative:
                    yield Case(window, d // 4, d % 4, negative)


def observation(row):
    if type(row) is not list or len(row) != 5:
        raise ValueError("expected finite, integer, NaN, safe, shared")
    return f"ResultBits::mk({', '.join(map(bit, row))})"


def predict(case):
    n = case.magnitude()
    shared = n >= 2 * B or (n >= B and n % 4 != 2)
    return observation([n < LIMIT, n < LIMIT, False, n < B, shared])


def certificate(case):
    args = f"{case.window}, {case.k}, {case.r}, {bit(case.negative)}"
    yield "    {"
    yield f"        sample({args}, le_of_leb(Refl()), le_of_leb(Refl()))"
    yield "    }"


INTEGERS = Probe("integer_rounding", "integer", "integer_observations", "IntegerRounding", certificate=certificate)
