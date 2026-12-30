"""Check the engine's answers for a valid view after zero or more buffer edits.

The TypedArray and buffer slots are inputs. The two byte lengths, the
element count, byte offset, brand and object identity come from the engine.
"""
from collections import Counter
from dataclasses import dataclass
import re

from element_table import TAGS
from probe_results import Probe, bit, prove
from view_probes import ERROR, MISSING


def answer(row):
    if isinstance(row, str) and row in MISSING | {"no Float16"}:
        return row
    if (not isinstance(row, list) or len(row) != 7 or type(row[0]) is not bool
            or row[1] not in ("same", ERROR)):
        raise ValueError(f"expected brand, buffer identity and five sizes, got {row!r}")
    for n in row[2:]:
        if n != ERROR and (type(n) is not int or not 0 <= n <= 64):
            raise ValueError(f"expected size or TypeError, got {n!r}")
    return tuple(row)


@dataclass(frozen=True)
class Case:
    tag: str
    storage: str
    length: int | None
    edits: tuple[int | None, ...]
    receiver: str = "view"

    @property
    def width(self):
        return int(re.search(r"\d+", self.tag)[0]) // 8

    def input(self):
        return [self.storage, self.width, self.length, list(self.edits), self.receiver, self.tag + "Array"]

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
        if self.tag == "Float16":
            needed.add("no Float16")
        return needed

    def view(self):
        n = 2 if self.length is None and self.storage in ("fixed", "shared") else self.length
        count = "None" if n is None else f"Some({n})"
        size = "None" if n is None else f"Some({n * self.width})"
        return f"TypedView::mk(0, {self.tag}Array, {self.width}, {count}, {size})"

    def final(self):
        return self.edits[-1] if self.edits else 3 * self.width

    def buffer(self):
        n = self.final()
        if self.storage == "growable":
            return "growing"
        if self.storage == "shared":
            return f"SharedBuffer(SharedBlock::mk(3, {n}), None)"
        limit = "Some(64)" if self.storage == "resizable" else "None"
        if n is None:
            return f"DetachedBuffer({limit})"
        return f"LocalBuffer(List::replicate({n}, 0), {limit})"


def cases():
    for tag in TAGS.values():
        w = Case(tag, "fixed", None, ()).width
        for length in (None, 0, 1):
            for kind in ("fixed", "shared", "resizable", "growable"):
                yield Case(tag, kind, length, ())
            for kind in ("fixed", "resizable"):
                yield Case(tag, kind, length, (None,))
            for size in sorted({0, w - 1, w, 2*w - 1, 2*w, 3*w - 1, 4*w}):
                yield Case(tag, "resizable", length, (size,))
            yield Case(tag, "resizable", length, (0, 3*w))
            for size in sorted({4*w - 1, 4*w} - {3*w}):
                yield Case(tag, "growable", length, (size,))
    for receiver in ("null", "fake", "proxy", "data", "buffer"):
        for storage, edits in (("fixed", ()), ("resizable", (0,)), ("resizable", (None,)), ("shared", ())):
            yield Case("Uint16", storage, None, edits, receiver)


@dataclass(frozen=True)
class Observation:
    case: Case
    actual: tuple

    def term(self):
        c = self.case
        x = {"view": "Object(1)", "data": "Object(3)", "buffer": "Object(0)", "fake": "Object(4)",
             "proxy": "Object(5)", "null": "Null"}[c.receiver]
        shared = bit(c.storage in ("shared", "growable"))
        return f"observe(base, {c.view()}, {c.buffer()}, {c.final() or 0}, {x}, {shared})"

    def proposal(self):
        reads = int(self.case.storage == "growable")

        def item(x):
            if x == ERROR:
                return "ViewProbe::error(0)"
            if x == "same":
                return "ViewProbe::value(Object(0), 0)"
            return f"ViewProbe::value(Views::size({x}), {reads})"

        return "Snapshot::mk(" + ", ".join([bit(self.actual[0]), *map(item, self.actual[1:])]) + ")"

    def certificate(self):
        c = self.case
        if c.receiver != "view":
            return ["    { Refl() }"]
        k, size, offset = self.actual[2:5]
        if ERROR in (k, size, offset):
            raise ValueError(f"unexpected throw on a branded receiver {self}")
        n = c.final()
        cached = "None" if n is None else f"Some({n})"
        body = []
        lengths = "Refl(), Refl()"
        if c.length is None and c.storage in ("resizable", "growable") and n is not None and n >= c.width:
            w = f"TypedWitness::mk({c.view()}, {c.buffer()}, {cached})"
            body.append(f"        have counts := window({w}, {n}, {k}, "
                        "⟨Refl(), Refl(), Refl(), Refl()⟩, Refl(), by decide, by decide);")
            lengths = "counts.left, counts.right"
        if c.storage == "growable":
            call = f"grown(base, {c.view()}, {n}, {k}, {size}, {offset}, by omega, {lengths}, Refl())"
        else:
            shared = bit(c.storage == "shared")
            call = (f"quiet(base, {c.view()}, {c.buffer()}, {n or 0}, {shared}, {cached}, "
                    f"{k}, {size}, {offset}, Refl(), {lengths}, Refl())")
        return ["    {", *body, "        " + call, "    }"]


PROBE = Probe("typed_getters_checked", "typedviews", "typed_observations", "TypedProbe",
              "(base: ViewProbe::Machine)", certificate=Observation.certificate)


def observations(inputs, samples):
    rows = {}
    counts = {}
    if not samples or inputs != list(cases()):
        raise ValueError("expected complete TypedArray fixtures and at least one engine")
    for engine, results in samples.items():
        missing = Counter()
        supported = set()
        for case, actual in zip(inputs, results, strict=True):
            if isinstance(actual, str):
                if actual not in case.features():
                    raise ValueError(f"{engine}: unexpected omission {actual} for {case}")
                missing[actual] += 1
            else:
                supported.update(case.features())
                if actual != rows.setdefault(case, actual):
                    raise ValueError(f"{engine}: {case} gave {actual}, other engine gave {rows[case]}")
        if supported.intersection(missing):
            raise ValueError(f"{engine}: inconsistent omissions {missing}")
        counts[engine] = len(inputs) - sum(missing.values()), dict(missing)
    return [Observation(c, a) for c, a in rows.items()], counts


def check(inputs, samples, replay):
    rows, counts = observations(inputs, samples)
    prove(PROBE, [(o, o.proposal()) for o in rows], [], replay)
    return counts
