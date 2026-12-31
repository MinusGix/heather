"""Check ordered trap effects and answers against ProxyStatus::own_keys.

The Python classifier proposes a result, a state at the end of the read
and two earlier states. All are checked by the emitted Heather equations.
"""
from dataclasses import dataclass
from itertools import permutations, product

from probe_results import Probe, bit, compare


KEYS = {"a": "KeyProof::word", "b": 'StringKey(JSString::ascii("b"))',
        "s": "KeyProof::s0", "extra": "KeyProof::s1"}
REQUESTS = KEYS | {"length": "JSArray::length", "ownKeys": 'StringKey(JSString::ascii("ownKeys"))',
                   **{str(i): f"KeyProof::numeral(KeyProof::low({i}))" for i in range(10)}}
VALUES = {k: f"{t}.value()" for k, t in KEYS.items()} | {"bad": "Object(6)", "nil": "Null"}
ERRORS = {"TypeError": "Raised(Object(7))", "sentinel": "Raised(Object(4))"}


def vector(terms):
    return "[" + ", ".join(terms) + "]"


def key(name, allowed=KEYS):
    if type(name) is not str or name not in allowed:
        raise ValueError("unknown property key")
    return allowed[name]


def identifier(i):
    if type(i) is not int or not 0 <= i <= 7:
        raise ValueError("unexpected object identity")
    return i


def event(data):
    match data:
        case ["get", obj, k, receiver]:
            return f"Got({identifier(obj)}, {key(k, REQUESTS)}, Object({identifier(receiver)}))"
        case ["call", obj, receiver, list(args)]:
            vs = vector(f"Object({identifier(i)})" for i in args)
            return f"Called({identifier(obj)}, Object({identifier(receiver)}), {vs})"
        case ["keys", obj]:
            return f"Listed({identifier(obj)})"
        case ["open", obj]:
            return f"Asked({identifier(obj)})"
        case ["desc", obj, k]:
            return f"Looked({identifier(obj)}, {key(k)})"
        case _:
            raise ValueError("unexpected ownKeys event")


def keys(names):
    return vector(key(k) for k in names)


def decode(row):
    if not isinstance(row, list) or len(row) != 6 or not isinstance(row[1], list):
        raise ValueError("expected ownKeys result, trace and target flags")
    reply, events, *flags = row
    log = [event(e) for e in events]
    if isinstance(reply, list):
        result = f"Sent({keys(reply)})"
    elif isinstance(reply, str) and reply in ERRORS:
        result = ERRORS[reply]
        # The only observable error from the fixture itself is a fresh
        # TypeError. The user-thrown sentinel retains its own identity.
        if reply == "TypeError":
            log.append("Issued(TypeError)")
    else:
        raise ValueError("unexpected ownKeys result")
    return f"Observation::mk({result}, {vector(reversed(log))}, {', '.join(map(bit, flags))})"


def stage(name):
    if name.startswith("item."):
        return f"Element({int(name[5:])})"
    if name.startswith("desc."):
        return f"Descriptor({key(name[5:])})"
    return name


@dataclass(frozen=True)
class Case:
    items: tuple[str, ...]
    open: bool = True
    fixed: bool = False
    symbol: bool = False
    at: str = "TrapGetter"
    edit: str = "Keep"
    mode: str = "Present"

    def input(self):
        return [self.mode, self.open, self.fixed, self.symbol, self.at, self.edit, list(self.items)]

    def script(self):
        return (f"Script::mk({self.mode}, {stage(self.at)}, {self.edit}, "
                f"KeyProof::low({len(self.items)}), {bit(self.symbol)})")

    def initial(self):
        items = vector(VALUES[x] for x in self.items)
        return f"start({self.mode}, {bit(self.open)}, {bit(self.fixed)}, {items})"

    def term(self):
        return f"observe(b, {self.script()}, {self.initial()})"


def cases():
    rows = []
    # Every order and subset of three identities, including a second
    # symbol with the same description. Vary both descriptor kinds.
    for n in range(4):
        for xs in permutations(("a", "s", "extra"), n):
            rows.extend(Case(xs, *flags) for flags in product((False, True), repeat=3))
    for xs in (("a", "b", "s", "extra"), ("a", "a"), ("s", "s"), ("s", "extra", "s"),
               ("nil", "a"), ("bad", "s"), ("a", "a", "nil"), ("s", "s", "bad")):
        rows.extend(Case(xs, flag) for flag in (False, True))
    for mode in ("Dead", "Absent", "NullTrap", "NonCallable", "PrimitiveResult"):
        rows.append(Case((), mode=mode))
    stages = ("TrapGetter", "InvokeTrap", "Measure", "item.0", "item.1", "Extensible", "Enumerate",
              "desc.a", "desc.s")
    for at in stages:
        for edit in ("Interrupt", "Revoke", "Close", "LockName", "DropName"):
            for xs in (("s",), ("s", "a"), ("s", "extra")):
                rows.append(Case(xs, at=at, edit=edit))
        for xs in (("s",), ("s", "a")):
            rows.append(Case(xs, False, at=at, edit="DropName"))
    for xs in (("a", "a", "s"), ("s", "s", "a"), ("bad", "a", "s"), ("s", "nil", "a"), ("s", "extra", "a")):
        for at in ("item.1", "item.2", "Extensible", "Enumerate", "desc.a"):
            rows.append(Case(xs, fixed=True, at=at, edit="Interrupt"))
    # Even after recording a missing non-configurable key, a later
    # descriptor lookup can throw before validation begins.
    rows.extend(Case(("s",), flag, True, at="desc.s", edit="Interrupt") for flag in (False, True))
    for mode in ("Absent", "NullTrap"):
        for edit in ("DropName", "Revoke", "Interrupt"):
            rows.append(Case((), at="TrapGetter", edit=edit, mode=mode))
        rows.append(Case((), at="Enumerate", edit="Interrupt", mode=mode))
    return rows


class Stop(Exception):
    pass


def proposal(case):
    events, states = [], []
    open_, present, fixed, revoked = case.open, True, case.fixed, case.mode == "Dead"

    def visit(at, *e):
        nonlocal open_, present, fixed, revoked
        events.append(list(e))
        if case.at == at:
            if case.edit == "DropName" and not fixed:
                present = False
            elif case.edit == "LockName":
                fixed = True
            elif case.edit == "Close":
                open_ = False
            elif case.edit == "Revoke":
                revoked = True
            elif case.edit == "Interrupt":
                raise Stop("sentinel")

    def checkpoint(n=0):
        attrs = ", ".join(map(bit, (open_, present, fixed, revoked)))
        history = vector(event(e) for e in reversed(events))
        remaining = vector(VALUES[k] for k in case.items[n:])
        states.append(f"State::mk({attrs}, {history}, {remaining}, {n})")

    def snapshot():
        visit("Enumerate", "keys", 0)
        return ["a", "s"] if present else ["s"]

    def propose():
        if revoked:
            return "TypeError"
        visit("TrapGetter", "get", 1, "ownKeys", 1)
        if case.mode in ("Absent", "NullTrap"):
            return snapshot()
        if case.mode == "NonCallable":
            return "TypeError"
        checkpoint()
        visit("InvokeTrap", "call", 2, 1, [0])
        if case.mode == "PrimitiveResult":
            return "TypeError"
        checkpoint()
        visit("Measure", "get", 3, "length", 3)
        for i, item in enumerate(case.items):
            visit(f"item.{i}", "get", 3, str(i), 3)
            if item not in KEYS:
                return "TypeError"
        checkpoint(len(case.items))
        offered = set(case.items)
        if len(offered) != len(case.items):
            return "TypeError"
        visit("Extensible", "open", 0)
        may_grow = open_
        names = snapshot()
        required = set()
        for k in names:
            visit("desc." + k, "desc", 0, k)
            if (k == "a" and present and fixed) or (k == "s" and case.symbol):
                required.add(k)
        accept = required <= offered if may_grow else set(names) == offered
        return list(case.items) if accept else "TypeError"

    try:
        reply = propose()
    except Stop as error:
        reply, = error.args
    return [reply, events, open_, present, fixed, revoked], states


def predict(case):
    return decode(proposal(case)[0])


def certificate(case):
    _, states = proposal(case)
    if len(states) != 3:
        return ["    { rw(reduction); Refl() }"]
    u, v, t = states
    return ["    {", f"        rw(validate(b, {case.script()}, {case.initial()},",
            f"            {u},", f"            {v},", f"            {t},",
            f"            {keys(case.items)}, Refl(), Refl(), Refl(), Refl()));", "        Refl()", "    }"]


PROBE = Probe("ownkey_checked", "ownkey", "ownkey_checkpoint", "OwnKeyProbe", "(b: Base)", certificate=certificate)


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all proxy key cases and at least one engine")
    rows = {name: [decode(row) for row in samples] for name, samples in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=predict)
