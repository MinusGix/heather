"""Check the final slots of each fixture against both generated sets of getters.

Engines construct and change the buffers. Only the final slots, independent
getter calls and chosen lengths are inputs to the formal comparison.
"""
from dataclasses import dataclass

from probe_results import Probe, prove

ERROR = "TypeError"
MISSING = {"no resize", "no detach", "no shared", "no grow"}


def answer(row):
    if isinstance(row, str) and row in MISSING:
        return row
    if not isinstance(row, list) or len(row) != 3 or row[0] not in ("same", "other", ERROR):
        raise ValueError(f"expected three getter answers, got {row!r}")
    for n in row[1:]:
        if n not in (ERROR, "-0") and (type(n) is not int or n < 0):
            raise ValueError(f"expected a byte count or an exception, got {n!r}")
    return tuple(row)


@dataclass(frozen=True)
class Case:
    storage: str
    offset: int
    length: int | None
    edits: tuple[int | None, ...]
    receiver: str = "view"

    def input(self):
        return [self.storage, self.offset, self.length, list(self.edits), self.receiver]

    def features(self):
        needed = set()
        if self.storage == "resizable":
            needed.add("no resize")
        if self.storage in ("shared", "growable"):
            needed.add("no shared")
        if self.storage == "growable":
            needed.add("no grow")
        if None in self.edits:
            needed.add("no detach")
        return needed

    def snapshot(self):
        length = self.length
        if length is None and self.storage in ("fixed", "shared"):
            length = 3 - self.offset
        n = self.edits[-1] if self.edits else 3
        receiver = {"view": "Object(1)", "fake": "Object(3)", "proxy": "Object(4)", "null": "Null"}[self.receiver]
        return Snapshot(self.storage, self.offset, length, n, receiver)


def cases():
    for offset in range(4):
        for length in [None, *range(4 - offset)]:
            for storage in ("fixed", "shared", "resizable", "growable"):
                yield Case(storage, offset, length, ())
            for kind in ("fixed", "resizable"):
                yield Case(kind, offset, length, (None,))
            for size in (0, 1, 2, 4, 8):
                yield Case("resizable", offset, length, (size,))
            yield Case("resizable", offset, length, (0, 3))
            for size in (4, 8):
                yield Case("growable", offset, length, (size,))
    for receiver in ("null", "fake", "proxy"):
        for kind, edits in (("fixed", ()), ("resizable", (None,)), ("growable", (4,))):
            yield Case(kind, 1, None, edits, receiver)


@dataclass(frozen=True)
class Snapshot:
    storage: str
    offset: int
    length: int | None
    n: int | None
    receiver: str

    def expected(self):
        if self.receiver != "Object(1)":
            return (ERROR, ERROR, ERROR), (ERROR, ERROR, ERROR)
        if self.n is None or self.offset + (self.length or 0) > self.n:
            return ("same", ERROR, ERROR), ("same", 0, 0)
        size = self.n - self.offset if self.length is None else self.length
        row = ("same", size, self.offset)
        return row, row

    def view(self):
        length = "None" if self.length is None else f"Some({self.length})"
        return f"DataView::mk(0, {self.offset}, {length})"

    def buffer(self):
        if self.storage == "growable":
            return "growing"
        if self.storage == "shared":
            return "SharedBuffer(SharedBlock::mk(3, 3), None)"
        limit = "Some(8)" if self.storage == "resizable" else "None"
        if self.n is None:
            return f"DetachedBuffer({limit})"
        return f"LocalBuffer(List::replicate({self.n}, 0), {limit})"

    def term(self):
        return f"observe(base, {self.view()}, {self.buffer()}, {self.n or 0}, {self.receiver})"

    def proposal(self):
        release, draft = self.expected()
        reads = int(self.storage == "growable" and self.receiver == "Object(1)")

        def item(x):
            if x == ERROR:
                return f"error({reads})"
            if x == "same":
                return "value(Object(0), 0)"
            return f"value(Views::size({x}), {reads})"

        values = [item(x) for x in (*release, *draft[1:])]
        return "Both::mk(" + ", ".join(values) + ")"

    def certificate(self):
        if self.storage == "growable" and self.receiver == "Object(1)":
            k = self.expected()[0][1]
            proof = f"grown(base, {self.view()}, {self.n}, {k}, by omega, Refl(), Refl())"
            return [f"    {{ {proof} }}"]
        return ["    { Refl() }"]


PROBE = Probe("view_getters_checked", "views", "view_observations", "ViewProbe",
              "(base: Machine)", certificate=Snapshot.certificate)


def score(inputs, results):
    release = draft = same = 0
    skipped = {}
    for case, actual in zip(inputs, results, strict=True):
        if isinstance(actual, str):
            if actual not in case.features():
                raise ValueError(f"unexpected omission {actual} for {case}")
            skipped[actual] = skipped.get(actual, 0) + 1
            continue
        old, latest = case.snapshot().expected()
        if actual not in (old, latest):
            raise ValueError(f"{case} gave {actual}, expected {old} or {latest}")
        if old == latest:
            same += 1
        elif actual == old:
            release += 1
        else:
            draft += 1
    if not same or release and draft:
        raise ValueError(f"inconsistent getter results ({same} common, {release} release, {draft} draft)")
    return same, release, draft, skipped


def check(inputs, samples, replay):
    if not samples or inputs != list(cases()):
        raise ValueError("expected complete DataView fixtures and at least one engine")
    states = dict.fromkeys(c.snapshot() for c in inputs)
    prove(PROBE, [(s, s.proposal()) for s in states], [], replay)
    return {engine: score(inputs, results) for engine, results in samples.items()}
