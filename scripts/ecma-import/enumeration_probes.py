"""Check creation order on arrow functions through all four public projections."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, compare


KEYS = {"length": "LengthToken", "name": "NameToken", "a": "AddedToken"}
FIELDS = {"length": "LengthField", "name": "NameField"}
VALUES = {"length": 0, "name": "fn", "a": 1}


def vector(items):
    return "[" + ", ".join(items) + "]"


@dataclass(frozen=True)
class Case:
    prior: tuple[str, ...]
    edits: tuple[str, ...]

    def input(self):
        return [self.prior, self.edits]

    def term(self):
        args = (vector(FIELDS[k] for k in seq) for seq in self.input())
        return f"predict({', '.join(args)})"


def cases():
    sequences = [xs for n in range(4) for xs in product(FIELDS, repeat=n)]
    return [Case(p, e) for p, e in product(sequences, repeat=2)]


def key(k):
    if type(k) is not str or k not in VALUES:
        raise ValueError("unexpected function key")
    return KEYS[k]


def data(v):
    if type(v) is int and v in (0, 1):
        return ("ZeroToken", "OneToken")[v]
    if v == "fn":
        return "FunctionToken"
    raise ValueError("unexpected function property value")


def pair(fields):
    if not isinstance(fields, list) or len(fields) != 2:
        raise ValueError("expected an entry pair")
    return vector([key(fields[0]), data(fields[1])])


def decode(row):
    if not isinstance(row, list) or len(row) != 5 or not all(isinstance(col, list) for col in row):
        raise ValueError("expected the preliminary reads and four array projections")
    columns = [vector(convert(v) for v in col) for convert, col in
               zip((data, key, key, data, pair), row, strict=True)]
    return f"Sample::mk({', '.join(columns)})"


def proposal(case):
    # Untrusted. The checked forecast uses the actual flags fold from
    # the heap proof. Order here is just insertion order of the literals.
    visible = [k for k in VALUES if k == "a" or k in case.edits]
    return [[VALUES[k] for k in case.prior], list(VALUES), visible,
            [VALUES[k] for k in visible], [[k, VALUES[k]] for k in visible]]


def predict(case):
    return decode(proposal(case))


PROBE = Probe("enumeration_order", "enumeration", "function_prediction", "FunctionOrder")


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected the complete function-order matrix and at least one engine")
    rows = {name: [decode(row) for row in samples] for name, samples in observations.items()}
    mismatches = compare(PROBE, inputs, rows, replay, predict=predict)
    for engine, samples in observations.items():
        counts = [0] * 5
        for case, observed in zip(inputs, samples, strict=True):
            for i, (a, b) in enumerate(zip(observed, proposal(case), strict=True)):
                counts[i] += a != b
        print(f"{engine} differing reads, ownKeys, keys, values, entries: {counts}")
    return mismatches
