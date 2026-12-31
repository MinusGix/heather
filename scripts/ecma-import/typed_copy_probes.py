"""Observe a Symbol copy and its indexed original on one TypedArray."""
from dataclasses import dataclass
from itertools import product

from element_table import TAGS
from probe_results import Probe, available, bit, compare


@dataclass(frozen=True)
class Case:
    tag: str
    kind: str
    fill: int

    def input(self):
        return [self.tag + "Array", self.kind, self.fill]

    def term(self):
        return f"trial(base, {self.tag}Array, {self.kind.title()}Cell, {self.fill})"

    def features(self):
        return (("no Float16",) if self.tag == "Float16" else ()) + (
            ("no resize",) if self.kind != "fixed" else ())

    def proposal(self, row):
        first, copy, same, x, y, kept, gone = row
        return f"({first}, {copy}, {same}, Ok(Some({x})), Ok(Some({y})), {kept}, {gone})"


def cases():
    return [Case(*row) for row in product(TAGS.values(), ("fixed", "tracking", "revived"), (0, 165, 255))]


def answer(row):
    if isinstance(row, str) and row in ("no Float16", "no resize"):
        return row
    if not isinstance(row, list) or len(row) != 7:
        raise ValueError("expected descriptor flags, value comparison, two deletions and two postconditions")
    return tuple(bit(v) for v in row)


def certificate(case):
    return ["    { witness(base, _, _, _) }"]


PROBE = Probe("typed_copy_checked", "typedcopy", "typed_copy_fixture", "TwinProbe",
              "(base: TypedTarget<ObjectHeap<Unit>>)", certificate=certificate,
              difference=lambda *_: "λ eq => by ground(eq)")


def predict(case):
    return case.proposal(answer([True, True, True, False, True, True, True]))


def check(inputs, samples, replay):
    if not samples or inputs != cases():
        raise ValueError("expected all copy fixtures and at least one engine")
    return compare(PROBE, inputs, available(inputs, samples), replay, predict=predict)
