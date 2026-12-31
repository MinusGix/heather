"""Compare invalid canonical assignments through a distinct receiver."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


@dataclass(frozen=True)
class Case:
    kind: str
    key: str
    frozen: bool
    throws: bool

    def input(self):
        return [self.kind, self.key, self.frozen, self.throws]

    def term(self):
        # Distinct identities allow different behavior in one arbitrary host.
        receiver, value = (3 if self.frozen else 2), (5 if self.throws else 4)
        return f'run(base, {self.kind}, JSString::ascii("{self.key}"), {receiver}, {value})'


def cases():
    return [Case(*row) for row in product(("Uint8Array", "BigInt64Array"), ("0", "-0"),
                                         (False, True), (False, True))]


def answer(row):
    if not isinstance(row, list) or len(row) != 3:
        raise ValueError("expected a result, conversion count and own-property flag")
    reply, count, present = row
    if type(count) is not int or not 0 <= count <= 1:
        raise ValueError("expected at most one primitive conversion")
    result = "Err(Null)" if reply == "throw null" else f"Ok(Some({bit(reply)}))"
    return f"({result}, {count}, {bit(present)})"


def certificate(case):
    spelling = "Inl" if case.key == "0" else "Inr"
    return [f"    {{ no_effect(base, _, _, _, _, {spelling}(Refl()), by decide) }}"]


PROBE = Probe("typed_receiver_checked", "typedreceiver", "typed_receiver_probe", "ReceiverProbe",
              "(base: Base)", certificate=certificate, difference=lambda *_: "λ eq => by ground(eq)")


def predict(case):
    return answer([True, 0, False])
