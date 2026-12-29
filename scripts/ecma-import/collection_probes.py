"""Ordered Map and Set contents, calls and completions for real intrinsic calls."""
from dataclasses import dataclass

from probe_results import Probe, bit

BASE = Probe("collections", "collection", "collection_observations", "CollectionProbe")
REFS = ("map", "set", "callback", "object", "twin", "mapProxy", "setProxy", "revoked", "error")
TAGS = {**{tag: f"Object({i})" for i, tag in enumerate(REFS)},
        "undefined": "Undefined", "null": "Null", "true": "Boolean(true)", "false": "Boolean(false)",
        "symbol": "Symbol(0)", "other": "Symbol(1)",
        "0": "Number(JSNumber::zero(false))", "-0": "Number(JSNumber::zero(true))",
        "NaN": "Number(JSNumber::nan)", "inf": "Number(Inf(false, ()))", "negInf": "Number(Inf(true, ()))",
        "1": "Number(JSNumber::one)", "2": "Collections::second",
        **{x + "n": f"BigInt({x})" for x in ("0", "1", "-1")},
        **{"s:" + x: f'Str(JSString::ascii("{x}"))' for x in ("", "0", "x")}}
METHODS = {"MapGet", "MapSet", "MapDelete", "MapHas", "MapClear", "MapSize", "Insert", "Compute",
           "SetAdd", "SetDelete", "SetHas", "SetClear", "SetSize"}
EDITS = {"MapSet", "MapDelete", "MapClear", "SetAdd", "SetDelete", "SetClear", "Insert"}


def value(tag):
    if type(tag) is not str or tag not in TAGS:
        raise ValueError(f"unknown collection value {tag!r}")
    return TAGS[tag]


def sequence(items, render):
    if not isinstance(items, (tuple, list)):
        raise ValueError("expected a collection sequence")
    return "[" + ", ".join(render(item) for item in items) + "]"


def pair(data):
    if not isinstance(data, (tuple, list)) or len(data) != 2:
        raise ValueError("expected a pair")
    return data


def completion(data):
    kind, tag = pair(data)
    if kind not in ("ok", "err"):
        raise ValueError("expected a completion")
    return f"{kind.title()}({value(tag)})"


def event(data):
    receiver, args = pair(data)
    return f"Invocation::mk({value(receiver)}, {sequence(args, value)})"


def entry(data):
    key, item = pair(data)
    return f"({value(key)}, {value(item)})"


def observation(data):
    if not isinstance(data, list) or len(data) != 5:
        raise ValueError("expected a collection observation")
    result, calls, errors, entries, elements = data
    if errors not in ([], ["TypeError"]) or (bool(errors) != (result == ["err", "error"])):
        raise ValueError("unexpected exception allocation")
    trace = f"Trace::mk({sequence(calls, event)}, {sequence(errors, str)})"
    return (f"Observation::mk({completion(result)}, {trace}, "
            f"{sequence(entries, entry)}, {sequence(elements, value)})")


@dataclass(frozen=True)
class Request:
    op: str
    key: str = "undefined"
    arg: str = "undefined"
    receiver: str = ""

    def __post_init__(self):
        if self.op not in METHODS:
            raise ValueError("unexpected intrinsic")
        for tag in self.input()[1:]:
            if tag == "error":
                raise ValueError("error identity is reserved for allocation")
            value(tag)

    def input(self):
        base = self.receiver or ("set" if self.op.startswith("Set") else "map")
        return [self.op, base, self.key, self.arg]

    def term(self):
        method, obj, key, arg = self.input()
        return f"Request::mk({method}, {value(obj)}, {value(key)}, {value(arg)})"


@dataclass(frozen=True)
class Case:
    op: Request
    initial: tuple[Request, ...] = ()
    edits: tuple[Request, ...] = ()
    reply: tuple[str, str] = ("ok", "undefined")

    def __post_init__(self):
        if any(r.op not in EDITS or r.receiver for r in self.initial + self.edits):
            raise ValueError("a setup or callback edit must be a direct mutation")
        if self.op.op != "Compute" and (self.edits or self.reply != ("ok", "undefined")):
            raise ValueError("callback only for computed insertion")
        if self.reply[1] == "error":
            raise ValueError("a callback cannot supply the allocated error")
        completion(self.reply)

    def input(self):
        return [[r.input() for r in self.initial], self.op.input(), [r.input() for r in self.edits], self.reply]

    def term(self):
        initial = sequence(self.initial, Request.term)
        if self.op in (Request("MapSize"), Request("SetSize")):
            # CollectionProbe::measured proves this is exactly the
            # intrinsic with that receiver, including setup effects.
            return f"measure({initial}, {bit(self.op.op == 'SetSize')})"
        return (f"observe({initial}, {self.op.term()}, {sequence(self.edits, Request.term)}, "
                f"{completion(self.reply)})")


# Cross every language type with identity and a distinct neighbour.
# The two symbols share a description. The two plain objects share a shape.
PAIRS = tuple((x, x) for x in TAGS if x not in ("1", "2", "error")) + (
    ("-0", "0"), ("0", "-0"), ("NaN", "0"), ("0", "0n"), ("0n", "false"),
    ("true", "1n"), ("inf", "negInf"), ("-1n", "1n"), ("symbol", "other"),
    ("s:0", "0"), ("s:", "s:x"), ("undefined", "null"), ("object", "twin"),
    ("map", "mapProxy"), ("set", "setProxy"), ("object", "callback"),
)


def invalid(methods):
    for method in methods:
        owners = ("object", "undefined", "null", "symbol", "0n", "false")
        owners += ("map", "setProxy") if method.startswith("Set") else ("set", "mapProxy")
        for obj in owners:
            yield Case(Request(method, "NaN", "callback", obj))


def cases():
    yield from invalid(sorted(METHODS - {"Insert", "Compute"}))
    for first, key in PAIRS:
        for method in ("MapHas", "MapGet", "MapDelete", "MapSet", "SetAdd", "SetHas", "SetDelete"):
            is_set = method.startswith("Set")
            # A stored undefined must be distinguishable from absence.
            init = (Request("SetAdd", first),) if is_set else (Request("MapSet", first, "undefined"),)
            op = Request(method, key, "other" if method == "MapSet" else "undefined")
            yield Case(op, init)
    for owner, insert in (("Map", "MapSet"), ("Set", "SetAdd")):
        store = Request(insert, "NaN", "-0" if owner == "Map" else "undefined")
        next_key = Request(insert, "-0", "symbol" if owner == "Map" else "undefined")
        remove = Request(owner + "Delete", "NaN")
        clear = Request(owner + "Clear")
        histories = [(), (store, store), (store, next_key), (store, next_key, remove), (store, next_key, clear),
                     (store, next_key, remove, store), (store, next_key, clear, next_key)]
        for init in histories:
            for op in (clear, Request(owner + "Size"), remove, store, Request(owner + "Has", "0")):
                yield Case(op, init)
            if owner == "Map":
                yield Case(Request("MapGet", "NaN"), init)


def upserts():
    yield from invalid(("Insert", "Compute"))
    for first, key in PAIRS:
        initial = (Request("MapSet", first, "undefined"),)
        yield Case(Request("Insert", key, "-0"), initial)
        yield Case(Request("Compute", key, "callback"), initial, reply=("ok", "other"))
        yield Case(Request("Compute", key, "callback"), initial, reply=("err", "object"))
    for key in ("-0", "0", "NaN", "s:0", "object", "revoked"):
        yield Case(Request("Insert", key, "-0"))
        yield Case(Request("Compute", key, "revoked"))
        yield Case(Request("Compute", key, "revoked"), (Request("MapSet", key, "true"),))
    for arg in ("undefined", "null", "symbol", "0n", "object", "mapProxy"):
        for init in ((), (Request("MapSet", "0", "s:x"),)):
            yield Case(Request("Compute", "-0", arg), init)
    for key in ("-0", "NaN", "symbol", "object", "1n", "s:0", "undefined", "map"):
        old = Request("MapSet", "null", "undefined")
        during = Request("MapSet", "0" if key == "-0" else key, "s:x")
        later = Request("MapSet", "true", "twin")
        drop = Request("MapDelete", key)
        clear = Request("MapClear")
        also = Request("SetAdd", key)
        initial = (old, during, drop)
        for edits in ((), (during,), (during, later), (later, during), (during, later, drop),
                      (during, clear, later), (during, clear, later, during), (during, later, drop, during),
                      (Request("Insert", key, "callback"), also), (clear, also, later)):
            for reply in (("ok", "false"), ("ok", "undefined"), ("err", "-0")):
                yield Case(Request("Compute", key, "callback"), initial, edits, reply)


# A compact untrusted witness for an edit script. No intermediate
# contents are assumptions. Each transition needs a separate Refl()
# against the generated method, and the callback entry proves absence.
class Witness:
    def __init__(self):
        self.maps, self.sets = [], []

    def suggest(self, op):
        data = self.sets if op.op.startswith("Set") else self.maps
        key = "0" if op.key == "-0" else op.key
        pos = next((i for i, r in enumerate(data) if r and r[0] == key), None)
        if op.op.endswith("Clear"):
            data[:] = [None] * len(data)
        elif op.op.endswith("Delete"):
            if pos is None:
                return ""
            data[pos] = None
        elif pos is None:
            data.append((key, "()" if data is self.sets else value(op.arg)))
        elif op.op == "MapSet":
            data[pos] = key, value(op.arg)
        else:
            return ""
        rows = sequence(data, lambda row: f"Live({value(row[0])}, {row[1]})" if row else "Vacant")
        return f".put_set(1, {rows})" if data is self.sets else f".put_map(0, {rows})"

    def walk(self, lines, edits, prefix, start):
        names = [start]
        for i, op in enumerate(edits):
            next_heap = prefix + str(i)
            lines.append(f"        let {next_heap} := {names[-1]}{self.suggest(op)};")
            names.append(next_heap)
        proof = "Refl()"
        for i in reversed(range(len(edits))):
            tail = sequence(edits[i + 1:], Request.term)
            proof = (f"prepend({edits[i].term()}, {tail}, {names[i]}, {names[i + 1]}, {names[-1]}, "
                     f"Refl(), {proof})")
        return names[-1], proof


def certificate(case):
    if len(case.initial) + len(case.edits) < 3 or case.op != Request("Compute", case.op.key, "callback"):
        return ["    { Refl() }"]
    lines = ["    {"]
    state = Witness()
    h, prepare = state.walk(lines, case.initial, "in", "start")
    key = "0" if case.op.key == "-0" else case.op.key
    if any(r and r[0] == key for r in state.maps):
        return ["    { Refl() }"]
    x = value(case.op.key)
    lines.append(f"        let called := after_call({h}, {x});")
    t, done = state.walk(lines, case.edits, "out", "called")
    lines.append(f"        rw(scripted({sequence(case.initial, Request.term)}, {x}, "
                 f"{sequence(case.edits, Request.term)}, {completion(case.reply)}, {h}, {t},")
    lines.extend([f"            {prepare}, Refl(),", f"            {done}));", "        Refl() }"])
    return lines


UPSERT = Probe("upserts", "upsert", "collection_steps", BASE.namespace, certificate=certificate)
