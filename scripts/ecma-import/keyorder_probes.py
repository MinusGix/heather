"""Propose own-key orders, then prove each proposal from the generated enumeration."""
from dataclasses import dataclass
from itertools import permutations

from probe_results import Probe, bit, compare

# The terms denote concrete strings and distinct symbols in key_words.hthr.
INDEX = {"zero": 0, "one": 1, "two": 2, "dec": 10, "final_index": (1 << 32) - 2}
NAME = {
    "edge": str((1 << 32) - 1), "over": str(1 << 32), "largest": str((1 << 53) - 1),
    "word": "a", "proto": "__proto__", "fraction": "1.0", "exponent": "1e0",
    "negative": "-0", "padded": "01", "blank": "",
    "low_digit": "\u0130",  # low byte alone spells '0'
    "surrogate": "\ud800",
}
SYMBOL = {"s0": 0, "s1": 1}
KEY = {k: str(value) for k, value in INDEX.items()} | NAME | SYMBOL


def vector(names):
    return "[" + ", ".join(names) + "]"


@dataclass(frozen=True)
class Case:
    created: tuple[str, ...]
    position: int
    drop: bool

    def input(self):
        return [[KEY[k] for k in self.created], self.position, self.drop]

    def term(self):
        i = self.position
        return (f"observe({vector(self.created[:i])}, {self.created[i]}, "
                f"{vector(self.created[i + 1:])}, {bit(self.drop)})")

    def chronological(self):
        i = self.position
        if self.drop:
            return (*self.created[:i], *self.created[i + 1:], self.created[i])
        return self.created

    def decode(self, row):
        # Missing, repeated and out-of-order keys remain observable.
        if not isinstance(row, list) or any(type(i) is not int or not 0 <= i < len(self.created) for i in row):
            raise ValueError("expected an array of known property identities")
        return vector(self.created[i] for i in row)


def cases():
    rows = []
    for sample in (("two", "final_index", "edge", "word", "s0"), ("s1", "negative", "zero", "padded", "s0")):
        rows.extend(Case(order, 0, drop) for order in permutations(sample) for drop in (False, True))
    all_keys = ("s1", "over", "low_digit", "proto", "dec", "surrogate", "negative", "two", "blank", "largest",
                "padded", "one", "s0", "fraction", "edge", "exponent", "word", "final_index", "zero")
    for order in (all_keys, ("s0", "s1"), ("edge", "largest", "over"), ("dec", "one", "two", "final_index", "zero")):
        rows.extend(Case(order, i, drop) for i in range(len(order)) for drop in (False, True))
    return rows


def indices(keys):
    return sorted((k for k in keys if k in INDEX), key=INDEX.__getitem__)


def groups(keys):
    return indices(keys), [k for k in keys if k in NAME], [k for k in keys if k in SYMBOL]


def predict(case):
    a, b, c = groups(case.chronological())
    return vector(a + b + c)


def sorted_proof(a):
    if not a:
        return "Triv"
    proof = f"single({a[-1]})"
    for x, y in zip(a[-2::-1], a[:0:-1], strict=True):
        if y == "final_index":
            step = f"before_top({INDEX[x]}, by omega)"
        else:
            step = f"before({INDEX[x]}, {INDEX[y]}, by omega, by omega, by omega)"
        proof = f"chain({x}, {y}, {step}, {proof})"
    return proof


def certificate(case):
    keys = case.chronological()
    a, b, c = groups(keys)
    parts = "empty"
    for i in reversed(range(len(keys))):
        k = keys[i]
        if k in INDEX:
            rest = indices(keys[i:])
            j = rest.index(k)
            parts = f"index({k}, {vector(rest[:j])}, {vector(rest[j + 1:])}, {k}_ok, {parts})"
        else:
            kind = "name" if k in NAME else "symbol"
            parts = f"{kind}({k}, {k}_ok, {parts})"
    return [f"    {{ done({vector(keys)}, {vector(a)}, {vector(b)}, {vector(c)},",
            f"        {parts}, {sorted_proof(a)}) }}"]


PROBE = Probe("keyorder_checked", "keyorder", "key_observation", "KeyProof", certificate=certificate)


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all key-order cases and at least one engine")
    rows = {name: [case.decode(row) for case, row in zip(inputs, samples, strict=True)]
            for name, samples in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=predict)
