"""Measure inferred object identity, missing reads and the assignment completion."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare

KINDS = ("empty", "fixed", "shared", "shrunk", "tracking", "detached")
FEATURES = {"shared": "no shared", "shrunk": "no resize", "tracking": "no resize", "detached": "no detach"}
RECEIVER = {
    "omitted": "None", "self": "Some(Object(1))", "alias": "Some(Object(2))", "absentValue": "Some(Undefined)",
    "nil": "Some(Null)", "bool": "Some(Boolean(false))", "nan": "Some(Number(JSNumber::nan))",
    "symbol": "Some(Symbol(0))", "integer": "Some(BigInt(1))", "object": "Some(Object(3))",
    "revoked": "Some(Object(4))",
}


@dataclass(frozen=True)
class Case:
    name: str
    kind: str
    other: str

    def input(self):
        return [self.name, self.kind, self.other]

    def setup(self):
        return f"base, {self.name}, {self.kind.title()}Frame"

    def term(self):
        return f"trial({self.setup()}, {bit(self.other == 'object')}, {RECEIVER[self.other]})"

    def proposal(self, result):
        same, found, missing, write, created = result
        reply = f"Err(Object(ticket({self.setup()})))" if write == "TypeError" else f"Ok(Some({bit(write)}))"
        return f"Some(({bit(same)}, {bit(found)}, {bit(missing)}, {reply}, {bit(created)}))"

    def same(self):
        return self.other in ("omitted", "self")


def cases():
    return [Case(*row) for row in product(("Uint8Array", "BigInt64Array"), KINDS, RECEIVER)]


def answer(row):
    if isinstance(row, str) and row in FEATURES.values():
        return row
    if not isinstance(row, list) or len(row) != 5:
        raise ValueError("expected identity, membership, missing-read, assignment and property flags")
    for i, field in enumerate(row):
        if i != 3 or field != "TypeError":
            bit(field)
    return tuple(row)


def certificate(case):
    return [f"    {{ predict(base, _, _, _, _, {bit(case.same())}, Refl(), Refl()) }}"]


PROBE = Probe("reflect_id_checked", "reflectid", "reflect_id_probe", "ReflectProbe",
              "(base: ReceiverProbe::Base)", certificate=certificate, difference=lambda *_: "λ eq => by ground(eq)")


def predict(case):
    same = case.same()
    return case.proposal((same, False, True, "TypeError" if same else True, False))


def observations(inputs, samples):
    if not samples or inputs != cases():
        raise ValueError("expected complete Reflect fixtures and at least one engine")
    answers = {}
    for engine, results in samples.items():
        supported = set()
        missing = set()
        rows = []
        for case, result in zip(inputs, results, strict=True):
            feature = FEATURES.get(case.kind)
            if isinstance(result, str):
                if result != feature:
                    raise ValueError(f"{engine}: unexpected omission {result} for {case}")
                missing.add(result)
                rows.append(None)
            else:
                supported.add(feature)
                rows.append(case.proposal(result))
        if supported.intersection(missing):
            raise ValueError(f"{engine}: inconsistent omissions {sorted(missing)}")
        answers[engine] = rows
    return answers


def check(inputs, samples, replay):
    return compare(PROBE, inputs, observations(inputs, samples), replay, predict=predict)
