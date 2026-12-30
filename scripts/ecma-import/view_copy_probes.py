"""Prove observations of DataView calls, including the user calls and the final bytes.

The engine supplies the right side of each equation. The certificate
selects a proof for that program. It never supplies an expected byte list.
"""
from collections import Counter
from dataclasses import dataclass

from element_table import TAGS
from probe_results import Probe, bit, prove

MISSING = {"no resize", "no detach", "no Float16", "no document.all"}
FLAGS = {True: "Boolean(true)", False: "Boolean(false)", "poison": "Object(6)",
         "web": "Object(7)", "undefined": "Undefined"}


def answer(row):
    if isinstance(row, str) and row in MISSING:
        return row
    if not isinstance(row, list) or len(row) != 3:
        raise ValueError(f"expected completion, calls and buffer, got {row!r}")
    result, calls, data = row
    if result not in ("undefined", "null", "RangeError", "TypeError"):
        raise ValueError(f"unexpected completion {result!r}")
    if not isinstance(calls, list) or any(type(i) is not int or i not in (4, 5, 6) for i in calls):
        raise ValueError(f"unexpected callback log {calls!r}")
    if data is not None:
        if not isinstance(data, list) or any(type(b) is not int or not 0 <= b < 256 for b in data):
            raise ValueError(f"expected bytes or a detached buffer, got {data!r}")
        data = tuple(data)
    return result, tuple(calls), data


@dataclass(frozen=True)
class Case:
    tag: str
    op: str
    route: str
    first: str = "Keep"
    second: str = "Keep"
    read: bool | str = "poison"
    write: bool | str = "poison"

    def input(self):
        return [self.tag, self.op, self.route, self.first, self.second, self.read, self.write]

    def features(self):
        edits = {self.first, self.second}
        if self.tag == "Float16":
            yield "no Float16"
        if "web" in (self.read, self.write):
            yield "no document.all"
        if "Detach" in edits:
            yield "no detach"
        if edits & {"Shrink", "Restore"}:
            yield "no resize"

    def limit(self):
        return "Some(12)" if "no resize" in self.features() else "None"

    def flag(self, op):
        # This argument to Get/SetViewValue is also checked by the two
        # method equalities in the certificate.
        if self.tag in ("Int8", "Uint8"):
            return "Boolean(true)"
        flag = self.read if op == "get" else self.write
        if flag == "omit":
            return "Undefined" if self.tag.startswith("Big") else "Boolean(false)"
        return FLAGS[flag]

    def action(self, op):
        receiver = "Object(2)" if self.op == "copy" and op == "get" else (
            "Object(3)" if self.route == "brand" else "Object(1)")
        request = "Number(JSSize::zero.number())" if receiver == "Object(2)" else "Object(4)"
        args = [receiver, request]
        if op == "set":
            args.append("Object(5)")
        if self.tag not in ("Int8", "Uint8"):
            flag = self.read if op == "get" else self.write
            args.append("None" if flag == "omit" else f"Some({FLAGS[flag]})")
        return f"λ p => p.{op}_{self.tag.lower()}({', '.join(args)})"

    def term(self):
        start = f"{self.limit()}, base"
        if self.op == "copy":
            return f"copy({start}, {self.action('get')}, {self.action('set')}, {self.first}, {self.second})"
        index = f"index_reply({self.first}, nine)" if self.route in ("value", "bounds") else (
            f"Reply::mk({self.first}, Err(Null))")
        value = f"reply(E{self.tag}, {self.second})" if self.route == "bounds" else (
            f"Reply::mk({self.second}, Err(Null))")
        return f"attempt({start}, {self.action(self.op)}, {index}, {value})"

    def proposal(self, actual):
        result, calls, data = actual
        thrown = {"undefined": "Ok(Some(Undefined))", "null": "Err(Null)"}
        error = "None" if result in thrown else f"Some({result})"
        events = "[" + ", ".join(f"event({i})" for i in calls) + "]"
        buffer = (f"DetachedBuffer({self.limit()})" if data is None else
                  f"LocalBuffer({list(data)}, {self.limit()})")
        output = f"Answer::mk({thrown.get(result, 'Err(Object(9))')}, Tape::mk({events}, {error}), {buffer})"
        return f"Some({output})" if self.op == "copy" else output

    def certificate(self):
        start = f"{self.limit()}, base, "
        edits = f"{self.first}, {self.second}"
        if self.op == "copy":
            actions = f"{self.action('get')}, {self.action('set')}"
            flags = f"{self.flag('get')}, {self.flag('set')}"
            data = "List::replicate(10, 0)" if "Restore" in (self.first, self.second) else "seed"
            return [f"    {{ copied({start}{actions}, {edits}, E{self.tag}, {flags}, "
                    f"{data}, Refl(), Refl(), λ p => Refl(), λ p => Refl()) }}"]
        start += f"{self.action(self.op)}, "
        if self.route != "value":
            start += f"{bit(self.op == 'set')}, "
        start += f"{self.flag(self.op)}, E{self.tag}"
        if self.route == "index":
            start += f", {self.first}"
        elif self.route == "value":
            start += f", {edits}, nine"
        elif self.route == "bounds":
            last = self.first if self.second == "Keep" else self.second
            reason = {"Keep": "Past", "Shrink": "TooSmall", "Detach": "Disconnected"}[last]
            start += f", {edits}, {reason}, Refl()"
        return [f"    {{ {self.route}_check({start}, λ p => Refl()) }}"]


def cases():
    for tag in TAGS.values():
        if tag == "Uint8Clamped":
            continue
        for read, write in (("omit", "omit"), (False, True), (True, False), (True, True),
                            ("poison", "undefined"), ("undefined", "poison"), ("poison", "web"), ("web", "poison")):
            yield Case(tag, "copy", "copy", read=read, write=write)
        for read in ("omit", True):
            yield Case(tag, "copy", "copy", "Shrink", "Restore", read, "poison")
        for op in ("get", "set"):
            for route in ("brand", "index", "bounds"):
                yield Case(tag, op, route)
            for edit in ("Shrink", "Detach"):
                yield Case(tag, op, "bounds", edit)
                if op == "set":
                    yield Case(tag, op, "bounds", "Keep", edit)
        yield Case(tag, "set", "value")
        yield Case(tag, "set", "value", "Shrink", "Restore")
        yield Case(tag, "set", "value", "Detach")
        yield Case(tag, "set", "index", "Detach")


PROBE = Probe("view_copy_checked", "viewcopy", "view_refusal", "AccessProbe",
              "(base: Machine)", certificate=Case.certificate)


def observations(inputs, samples):
    rows = {}
    counts = {}
    if not samples or inputs != list(cases()):
        raise ValueError("expected complete DataView programs and at least one engine")
    for engine, results in samples.items():
        missing = Counter()
        for case, actual in zip(inputs, results, strict=True):
            if isinstance(actual, str):
                if actual not in case.features():
                    raise ValueError(f"{engine}: unexpected omission {actual} for {case}")
                missing[actual] += 1
            elif actual != rows.setdefault(case, actual):
                raise ValueError(f"{engine}: {case} gave {actual}, other engine gave {rows[case]}")
        counts[engine] = len(inputs) - sum(missing.values()), dict(missing)
    return rows, counts


def check(inputs, samples, replay):
    rows, counts = observations(inputs, samples)
    prove(PROBE, [(c, c.proposal(actual)) for c, actual in rows.items()], [], replay)
    return counts
