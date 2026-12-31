"""Test the exact failure criterion of Object.create(parent, Object.getOwnPropertyDescriptors(x))."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare

PROBE = Probe("clone_checked", "clone", "clone_exact", "Clone")
VARIANTS = ("undefined", "number", "callable", "setterOnly")


@dataclass(frozen=True)
class Case:
    data: bool
    accessor: bool
    value: bool
    writable: bool
    getter: bool
    setter: bool
    variant: str
    inherit: bool
    shadow: bool

    def profile(self):
        return self.data, self.accessor, self.value, self.writable, self.getter, self.setter

    def input(self):
        return [*self.profile(), self.variant, self.inherit, self.shadow]

    def term(self):
        return f"clash({', '.join(map(bit, self.profile()))})"


def cases():
    return [Case(*mask, variant, inherit, shadow)
            for mask in product((False, True), repeat=6)
            for variant in VARIANTS
            for inherit, shadow in product((False, True), repeat=2)]


def predict(case):
    inherited = set()
    if case.data:
        inherited.update(("getter", "setter"))
    if case.accessor:
        inherited.update(("value", "writable"))
    return bit(any(getattr(case, field) for field in inherited))


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all clone cases and at least one engine")
    rows = {engine: [bit(answer) for answer in answers] for engine, answers in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=predict)
