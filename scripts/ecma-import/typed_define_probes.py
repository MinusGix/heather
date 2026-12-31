"""Twice define a typed element whose value invalidates its own index."""
from dataclasses import dataclass
from itertools import product

from element_table import TAGS
from probe_results import Probe, available, bit, compare


LAYOUT = {"detach": "FixedCell", "tracking": "TrackingCell", "fixed": "RevivedCell"}
QUIET = ("EmptyEdit", "SameFlags", "LockConfigurable", "LockEnumerable", "LockWritable", "ClearGetter", "ClearSetter")


@dataclass(frozen=True)
class Case:
    tag: str
    kind: str
    abrupt: bool

    def input(self):
        return [self.tag + "Array", self.kind, self.abrupt]

    def term(self):
        if self.kind in QUIET:
            return f"dry(base, {self.tag}Array, {self.kind})"
        return f"trial(base, {self.tag}Array, {LAYOUT[self.kind]}, {bit(self.abrupt)})"

    def features(self):
        required = ("no Float16",) if self.tag == "Float16" else ()
        return required if self.kind in QUIET else required + (
            "no detach" if self.kind == "detach" else "no resize",)

    def proposal(self, row):
        first, second, calls, valid, member = row
        return f"({first}, {second}, {calls}, {valid}, Ok(Some({member})))"


def cases():
    effects = [Case(*row) for row in product(TAGS.values(), LAYOUT, (False, True))]
    return effects + [Case(tag, k, True) for tag, k in product(TAGS.values(), QUIET)]


def result(value):
    if value == "null":
        return "ThrewNull"
    if value == "other":
        return "ThrewOther"
    return f"Returned({bit(value)})"


def answer(row):
    if isinstance(row, str) and row in ("no Float16", "no resize", "no detach"):
        return row
    if not isinstance(row, list) or len(row) != 5:
        raise ValueError("expected two outcomes, a call count, an argument check and membership")
    first, second, calls, valid, member = row
    if type(calls) is not int or not 0 <= calls <= 2**53 - 1:
        raise ValueError("expected a safe call count")
    return result(first), result(second), calls, bit(valid), bit(member)


def certificate(case):
    if case.kind in QUIET:
        return ["    { still_present(base, _, _) }"]
    return ["    { witness(base, _, _, _) }"]


PROBE = Probe("typed_define_checked", "typeddefine", "typed_define_quiet", "DefineProbe",
              "(base: Base)", certificate=certificate,
              difference=lambda *_: "λ eq => by ground(eq)")


def predict(case):
    if case.kind in QUIET:
        same = case.kind in ("EmptyEdit", "SameFlags")
        return case.proposal(answer([same, same, 0, True, True]))
    return case.proposal(answer(["null" if case.abrupt else True, False, 1, True, False]))


def check(inputs, samples, replay):
    if not samples or inputs != cases():
        raise ValueError("expected all definition fixtures and at least one engine")
    return compare(PROBE, inputs, available(inputs, samples), replay, predict=predict)
