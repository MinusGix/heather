"""Compare ArraySetLength against a consequence of the least-bound proof."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare

MAXIMUM = (1 << 32) - 1
EDGE = MAXIMUM - 7
ATTRS = (None, False, True)
EFFECTS = ("direct", "closed", "add1", "add2", "lock1", "lock2", "grow1", "grow2")


@dataclass(frozen=True)
class Case:
    base: int
    mask: int
    n: int
    locked: bool
    attr: bool | None
    effect: str = "plain"
    invalid: str = ""

    def input(self):
        return [self.base, self.mask, self.base + self.n, self.locked, self.attr, self.effect, self.invalid]

    def state(self, base):
        # Describe the heap left by the two conversions. Keep the order
        # in which the properties were installed, including the late 5.
        fixed = [base + 2 * i for i in (2, 0, 3, 1) if self.mask & (1 << i)]
        if self.effect.startswith("add"):
            fixed.append(base + 5)
        old = base + (9 if self.effect.startswith("grow") else 7)
        writable = not (self.locked or self.effect.startswith("lock"))
        return old, writable, fixed

    def args(self, base):
        old, writable, fixed = self.state(0)
        attr = "None" if self.attr is None else f"Some({bit(self.attr)})"
        start = f"{base} + " if base else ""
        indices = f"{fixed}.map(λ i => {base} + i)" if base else str(fixed)
        return f"{start}{old}, {bit(writable)}, {start}{self.n}, {attr}, {bit(not self.invalid)}, {indices}"

    def term(self):
        return f"forecast({self.args(self.base)})"


def cases():
    rows = [Case(0, mask, n, locked, attr)
            for mask, n, locked, attr in product(range(16), range(10), (False, True), ATTRS)]
    rows += [Case(0, mask, n, False, attr, effect)
             for mask, n, attr, effect in product((0, 2, 9, 15), (0, 3, 7, 8), ATTRS, EFFECTS)]
    rows += [Case(0, mask, n, False, attr, invalid=invalid)
             for mask, n, attr, invalid in product((0, 4), (1, 7, 9), ATTRS, ("configurable", "enumerable"))]
    rows += [Case(EDGE, mask, n, locked, attr)
             for mask, n, locked, attr in product((0, 5, 8, 15), (0, 4, 7), (False, True), ATTRS)]
    return rows


def observation(row):
    if not isinstance(row, list) or len(row) != 3:
        raise ValueError("expected success, size and writable")
    ok, size, write = row
    if type(size) is not int or not (0 <= size <= MAXIMUM):
        raise ValueError("expected an array length")
    return f"Observation::mk({bit(ok)}, {size}, {bit(write)})"


def propose(case):
    old, w, fixed = case.state(case.base)
    n = case.base + case.n
    if case.invalid or (not w and (case.attr or n != old)):
        return [False, old, w]
    size = max([n] + [i + 1 for i in fixed])
    return [size == n, size, w if case.attr is None else case.attr]


def certificate(case):
    if not case.base:
        return ["    { Refl() }"]
    # Keep unary comparisons on small naturals. The offset theorem
    # transports this computation all the way to the maximum length.
    ok, size, w = propose(case)
    return [f"    {{ shifted({case.base}, {case.args(0)}, {bit(ok)}, {size - case.base}, {size}, "
            f"{bit(w)}, Refl(), Refl()) }}"]


def difference(case, actual):
    # Project a differing field. Reducing equality of two enormous
    # lengths by recursion on unary naturals wastes the replay budget.
    ok, n, w = propose(case)
    for field, expected, test in (
        ("success", ok, actual.startswith(f"Observation::mk({bit(ok)},")),
        ("writable", w, actual.endswith(f", {bit(w)})")),
    ):
        if not test:
            order = "h.symm" if expected else "h"
            return f"λ h => impossible_ft(cong_fn(λ o => o.{field}, {order}))"
    size = int(actual.split(", ")[1])
    return f"λ h => {{ have eq: {n} = {size} := cong_fn(λ o => o.size, h); by omega }}"


PROBE = Probe("shrink_checked", "shrink", "array_offset", "JSArray", certificate=certificate, difference=difference)


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all array cases and at least one engine")
    rows = {engine: [observation(row) for row in answers] for engine, answers in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=lambda case: observation(propose(case)))
