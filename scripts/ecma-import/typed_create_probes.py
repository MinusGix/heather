"""Observe construction through the four getters and the validation performed by values()."""
from collections import Counter
from dataclasses import dataclass
import re

from element_table import TAGS
from probe_results import Probe, bit, prove
from view_probes import MISSING


def answer(row):
    if isinstance(row, str) and row in MISSING | {"no Float16"}:
        return row
    if not isinstance(row, list) or len(row) != 3:
        raise ValueError(f"expected a completion, calls and size, got {row!r}")
    result, calls, size = row
    if isinstance(result, list):
        if (len(result) != 4 or type(result[3]) is not bool
                or any(type(n) is not int or not 0 <= n <= 64 for n in result[:3])):
            raise ValueError(f"expected three counts and a validation result, got {result!r}")
        result = tuple(result)
    elif result not in ("null", "TypeError", "RangeError"):
        raise ValueError(f"unexpected completion {result!r}")
    if not isinstance(calls, list) or any(type(i) is not int or i not in (4, 5) for i in calls):
        raise ValueError(f"unexpected conversion log {calls!r}")
    if size is not None and (type(size) is not int or not 0 <= size <= 64):
        raise ValueError(f"expected size or detached buffer, got {size!r}")
    return result, tuple(calls), size


@dataclass(frozen=True)
class Hook:
    answer: int | None
    edit: str = "Keep"

    def input(self):
        return [self.edit, self.answer]

    def term(self):
        reply = "Err(Null)" if self.answer is None else f"Ok(Restricted::mk({self.answer}, by decide))"
        return f"Hook::mk({self.edit}, {reply})"


@dataclass(frozen=True)
class Case:
    tag: str
    kind: str
    size: int
    maximum: int | None
    first: Hook
    second: Hook | None
    later: int | str | None = None

    def input(self):
        return [self.tag, self.kind, self.size, self.maximum, self.first.input(),
                self.second.input() if self.second else None, self.later]

    def features(self):
        if self.tag == "Float16":
            yield "no Float16"
        if self.kind == "shared":
            yield "no shared"
        if self.kind == "resize":
            yield "no resize"
        if "Detach" in (self.first.edit, self.second and self.second.edit, self.later):
            yield "no detach"

    def buffer(self, n):
        limit = f"Some({self.maximum})" if self.maximum is not None else "None"
        if n == "Detach":
            return f"DetachedBuffer({limit})"
        if self.kind == "shared":
            return f"SharedBuffer(SharedBlock::mk(3, {n}), None)"
        return f"LocalBuffer(List::replicate({n}, 0), {limit})"

    def term(self):
        final = "None" if self.later is None else f"Some({self.buffer(self.later)})"
        second = "None" if self.second is None else f"Some({self.second.term()})"
        return f"run(base, {self.tag}Array, {self.buffer(self.size)}, {self.first.term()}, {second}, {final})"


def cases():
    for tag in TAGS.values():
        w = int(re.search(r"\d+", tag)[0]) // 8
        zero, one = Hook(0), Hook(1)
        for kind in ("fixed", "shared"):
            for length in (None, zero, one, Hook(2)):
                yield Case(tag, kind, 2 * w, None, Hook(w), length)
            yield Case(tag, kind, 2 * w + 1, None, zero, None)
            yield Case(tag, kind, 2 * w + 1, None, zero, Hook(2))
            yield Case(tag, kind, 2 * w, None, Hook(3 * w), None)
        # A one-element fixed view at zero. Exercise the exact last
        # indistinguishable size and the first visible extra element.
        for count in (None, one):
            for later in dict.fromkeys((0, w - 1, w, 2 * w - 1, 2 * w)):
                yield Case(tag, "resize", w, 2 * w, zero, count, later)
            yield Case(tag, "resize", 2 * w, 3 * w, Hook(w), count, w)
            yield Case(tag, "resize", 2 * w, 3 * w, Hook(w), count, "Detach")
            yield Case(tag, "resize", 2 * w, 3 * w, Hook(w), count, 3 * w)
        yield Case(tag, "resize", w, 2 * w, Hook(w), zero, 2 * w)
        yield Case(tag, "resize", w, 2 * w, Hook(w), None, 2 * w)
        yield Case(tag, "resize", 2 * w, 3 * w, zero, Hook(2), 2 * w - 1)
        for first, second in (
            (Hook(None, "Shrink"), one),
            (Hook(0, "Shrink"), one),
            (Hook(0, "Shrink"), Hook(1, "Restore")),
            (Hook(0, "Detach"), one),
            (Hook(0, "Detach"), Hook(None)),
            (zero, Hook(0, "Detach")),
            (zero, Hook(None, "Detach")),
            (zero, Hook(1, "Shrink")),
            (zero, Hook(0, "Shrink")),
            (Hook(w, "Shrink"), None),
        ):
            yield Case(tag, "resize", 10, 12, first, second)
        if w > 1:
            yield Case(tag, "fixed", 10, None, Hook(1, "Detach"), Hook(None))
            yield Case(tag, "fixed", 10, None, one, Hook(0, "Detach"))


@dataclass(frozen=True)
class Observation:
    case: Case
    actual: tuple

    def term(self):
        return self.case.term()

    def log(self):
        _, calls, size = self.actual
        events = ", ".join(f"AccessProbe::event({x})" for x in calls)
        capacity = "None" if size is None else f"Some({size})"
        return events, capacity

    def proposal(self):
        result = self.actual[0]
        log, capacity = self.log()
        exception = "None"
        if isinstance(result, tuple):
            k, size, offset, valid = result
            value = f"Ok(Some(readings({k}, {size}, {offset}, {bit(valid)})))"
        elif result == "null":
            value = "Err(Null)"
        else:
            value = "Err(Object(9))"
            exception = f"Some({result})"
        return f"Answer::mk({value}, AccessProbe::Tape::mk([{log}], {exception}), {capacity})"

    def certificate(self):
        c = self.case
        result, _, n = self.actual
        if not isinstance(result, tuple):
            if (result == "RangeError" and c.first.edit == "Keep" and c.first.answer is not None
                    and c.first.answer > c.size and c.second is None and c.later is None):
                start = f"Restricted::mk({c.first.answer}, by decide)"
                state = f"AccessProbe::step(initial({c.buffer(c.size)}), 4, Keep)"
                return ["    {",
                        f"        too_far(base, {c.tag}Array, {c.buffer(c.size)}, {c.first.term()},",
                        f"            {start}, {c.size}, {state},",
                        f"            {self.proposal()}, Refl(), Refl(), Refl(), Refl(), by decide, Refl())",
                        "    }"]
            return ["    { by rw(run, normalize) }"]
        if n is None or c.first.answer is None or c.second and c.second.answer is None:
            raise ValueError(f"unexpected success after detachment or thrown conversion: {self}")
        # The intermediate slots below are proof witnesses. Heather
        # checks them against the result of the constructor on the left.
        width = int(re.search(r"\d+", c.tag)[0]) // 8
        start = c.first.answer
        count = c.second.answer if c.second else None if c.kind == "resize" else (n - start) // width
        if count is not None and count < 0:
            raise ValueError(f"unexpected success beyond the buffer: {self}")
        elements = "None" if count is None else f"Some({count})"
        view = f"TypedArrayName::shape({c.tag}Array, 0, {start}, {elements})"
        state = f"AccessProbe::step(initial({c.buffer(c.size)}), 4, {c.first.edit})"
        if c.second:
            state = f"AccessProbe::step({state}, 5, {c.second.edit})"
        seen = n if c.later is None else c.later
        cached = "None" if seen == "Detach" else f"Some({seen})"
        w = f"TypedWitness::mk(v, {c.buffer(seen)}, {cached})"
        args = self.term().removeprefix("run(")[:-1]
        k, size, offset, valid = result
        log, capacity = self.log()
        return ["    {", f"        let v := {view};", f"        let w := {w};",
                f"        recorded({args}, v, {state}, w, {k}, {size}, {offset}, {bit(valid)},",
                f"            AccessProbe::Tape::mk([{log}], None), {capacity},",
                "            Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl())",
                "    }"]


PROBE = Probe("typed_construction_checked", "typedcreate", "typed_certificate", "CreationProbe",
              "(base: AccessProbe::Machine)", certificate=Observation.certificate)


def observations(inputs, samples):
    rows = {}
    counts = {}
    if not samples or inputs != list(cases()):
        raise ValueError("expected complete TypedArray constructor fixtures and at least one engine")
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
