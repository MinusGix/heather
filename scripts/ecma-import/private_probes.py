"""Observations of private access, class initialization and the HTML veto."""
from dataclasses import dataclass
import json

from assignment_probes import OPS as ASSIGN
from probe_results import Probe, bit

PRIVATE = Probe("private_members", "private", "private_observations", "PrivateProbe")
PLATFORM = Probe("private_browser", "private_browser", "private_observations", "PrivateProbe")
OPS = {"Install": "Install", "Check": "Check", "Read": "Read", **ASSIGN, "=": "Write"}
FIELDS = ("Field", "EmptyField", "Mixed", "PrivateFirst", "PublicFirst")
ACCESSORS = ("GetterOnly", "SetterOnly", "Pair")
PUBLIC = ("PrivateFirst", "PublicFirst")
TARGETS = {"Window": "WindowProxy", "Location": "Location", "Document": "OtherExotic",
           "All": "OtherExotic", "Element": "OrdinaryTarget"}


def value(v):
    if v is None:
        return "Null"
    if type(v) is bool:
        return f"Boolean({bit(v)})"
    names = {"self": "Object(1)", "origin": "Object(0)", "method": "Object(4)",
             "undefined": "Undefined", "replacement": "Symbol(1)"}
    if isinstance(v, str) and v in names:
        return names[v]
    raise ValueError(f"unexpected value {v!r}")


@dataclass(frozen=True)
class Case:
    site: str
    seed: str
    kind: str
    op: str
    effect: str = "Quiet"
    old: bool | str | None = None

    def input(self):
        return [self.site, self.seed, self.kind, self.op, self.effect, self.old]

    def term(self):
        site = self.site
        if site.startswith(("Browser", "Wrapped")):
            site = f"{site[:7]}Site({TARGETS[site[7:]]})"
        return (f"observe(Input::mk({site}, {self.seed}, {self.kind}, {OPS[self.op]}, "
                f"{self.effect}, {value(self.old)}))")

    def __str__(self):
        return f"{self.site} {self.seed} {self.kind} {self.op} {self.effect} old={json.dumps(self.old)}"


def cases():
    # Stamping the prototype or the target does not stamp its child or proxy.
    for site in ("PlainObject", "Frozen", "Inheriting", "Proxied", "Revoked"):
        for seed in ("Bare", "OnSelf", "OnOrigin", "OuterOnly", "BothNames"):
            for op in OPS:
                yield Case(site, seed, "Field", op, old=True if op == "&&=" else None)
        for effect in ("InstallRight", "InstallAndThrow", "FailRight"):
            for op in ASSIGN:
                yield Case(site, "Bare", "Field", op, effect)
    for kind in ("Method", *ACCESSORS, "EmptyField", "Mixed"):
        for op in OPS:
            yield Case("PlainObject", "OnSelf", kind, op, old=True if op == "&&=" else None)
    for site in ("Proxied", "Revoked"):
        for kind in ("Pair", "SetterOnly", "Method"):
            for op in OPS:
                yield Case(site, "OnSelf", kind, op, old=True if op == "&&=" else None)
    for op in ("Check", "Read", *ASSIGN):
        yield Case("PlainObject", "OnSelf", "Pair", op, "FailBase")
        yield Case("NullBase", "Bare", "Field", op)
    for op in ASSIGN:
        for effect in ("FailGet", "FailRight", "FailSet"):
            yield Case("PlainObject", "OnSelf", "Pair", op, effect, True if op == "&&=" else None)
    for op, keep in (("&&=", False), ("||=", True), ("??=", False)):
        for kind in ("Field", "GetterOnly", "Pair"):
            yield Case("PlainObject", "OnSelf", kind, op, "FailRight", keep)
    for site in ("PlainObject", "Frozen"):
        for kind in PUBLIC:
            for effect in ("Quiet", "FailInit"):
                yield Case(site, "Bare", kind, "Install", effect)
        for kind in ("Field", "Mixed"):
            for effect in ("FailInit", "Reenter"):
                yield Case(site, "Bare", kind, "Install", effect)
    yield Case("PlainObject", "OnSelf", "Field", "??=", "Quiet", "undefined")


def browser_cases():
    for platform in TARGETS:
        for kind in ("Field", "Method", "Pair", "Mixed"):
            yield Case("Browser" + platform, "Bare", kind, "Install")
            yield Case("Browser" + platform, "OnSelf", kind, "Check")
        yield Case("Browser" + platform, "Bare", "Field", "Install", "FailInit")
        yield Case("Browser" + platform, "Bare", "Field", "=", "InstallRight")
        yield Case("Browser" + platform, "Bare", "Field", "??=", "InstallRight")
        for kind in ("Field", "Pair"):
            for op in ("Check", "??="):
                yield Case("Wrapped" + platform, "OnSelf", kind, op)
            yield Case("Wrapped" + platform, "OnOrigin", kind, "Read")


def event(entry):
    receivers = {"self": "SelfObject", "origin": "Origin", "other": "Other"}
    if entry in ("Base", "Right", "Trap"):
        return entry
    if isinstance(entry, list) and len(entry) in (2, 3):
        name, receiver, *args = entry
        if isinstance(receiver, str) and receiver in receivers:
            if name == "Init" and not args:
                return f"Init({receivers[receiver]})"
            if name in ("Getter", "Setter") and args and isinstance(args[0], list):
                return f"{name}({receivers[receiver]}, [{', '.join(map(value, args[0]))}])"
    raise ValueError(f"unexpected event {entry!r}")


def slot(raw):
    if raw in ("Absent", "Present"):
        return raw
    if isinstance(raw, list) and len(raw) == 2 and raw[0] == "Stored":
        return f"Stored({value(raw[1])})"
    raise ValueError(f"unexpected private slot {raw!r}")


def observation(row):
    (outcome, answer), events, current, origin, outer, method, public = row
    if outcome not in ("Ok", "Err") or not isinstance(events, list):
        raise ValueError("invalid private observation")
    if outcome == "Err" and answer not in ("TypeError", None):
        raise ValueError(f"unexpected exception {answer!r}")
    # No catch in the programs. A TypeError is the only allocation and
    # always escapes. The user-code throw is the literal null.
    error = outcome == "Err" and answer == "TypeError"
    result = "Err(Object(10))" if error else f"{outcome}({value(answer)})"
    trace = ", ".join(map(event, events))
    errors = "[TypeError]" if error else "[]"
    return (f"Observation::mk({result}, [{trace}], {errors}, {slot(current)}, {slot(origin)}, "
            f"{bit(outer)}, {bit(method)}, {bit(public)})")


def prediction(case):
    """Untrusted proposal. The kernel checks the entire final observation."""
    events = []
    slots = {"self": "Absent", "origin": "Absent"}
    outer = tag = public = False
    kind, op, effect = case.kind, case.op, case.effect
    reenter = effect == "Reenter"

    class Raised(Exception):
        pass

    def refuse():
        raise Raised("TypeError")

    def stamp(obj):
        nonlocal tag, public, reenter
        denied = (case.site[:7] == ("Browser" if obj == "self" else "Wrapped")
                  and case.site[7:] in ("Window", "Location"))
        if kind in ("Mixed", "Method", *ACCESSORS):
            if denied or (tag if kind == "Mixed" else slots[obj] != "Absent"):
                refuse()
            if kind != "Mixed":
                slots[obj] = "Present"
                return
            tag = True
        if kind == "PublicFirst":
            if case.site == "Frozen":
                refuse()
            public = True
        if kind != "EmptyField":
            events.append(["Init", obj])
            if effect == "FailInit":
                raise Raised(None)
            if reenter:
                reenter = False
                stamp(obj)
        if denied or slots[obj] != "Absent":
            refuse()
        slots[obj] = ["Stored", "undefined" if kind == "EmptyField" else case.old]
        if kind == "PrivateFirst":
            if case.site == "Frozen":
                refuse()
            public = True

    def execute():
        nonlocal outer
        if case.seed in ("OuterOnly", "BothNames"):
            outer = True
        if case.seed in ("OnSelf", "BothNames"):
            stamp("self")
        if case.seed == "OnOrigin":
            stamp("origin")
        if op == "Install":
            stamp("self")
            return "self"
        events.append("Base")
        if effect == "FailBase":
            raise Raised(None)
        if op != "=":
            if case.site == "NullBase":
                refuse()
            if op == "Check":
                return slots["self"] != "Absent"
            if slots["self"] == "Absent" or kind == "SetterOnly":
                refuse()
            if kind == "Method":
                old = "method"
            elif kind in ACCESSORS:
                events.append(["Getter", "self", []])
                if effect == "FailGet":
                    raise Raised(None)
                old = case.old
            else:
                old = slots["self"][1]
            if op == "Read" or (op == "??=" and old not in (None, "undefined")):
                return old
            truth = old not in (False, None, "undefined")
            if (op == "&&=" and not truth) or (op == "||=" and truth):
                return old
        events.append("Right")
        if effect in ("InstallRight", "InstallAndThrow"):
            stamp("self")
        if effect in ("FailRight", "InstallAndThrow"):
            raise Raised(None)
        if case.site == "NullBase" or slots["self"] == "Absent" or kind in ("Method", "GetterOnly"):
            refuse()
        if kind in FIELDS:
            slots["self"] = ["Stored", "replacement"]
        else:
            events.append(["Setter", "self", ["replacement"]])
            if effect == "FailSet":
                raise Raised(None)
        return "replacement"

    try:
        result = ["Ok", execute()]
    except Raised as ex:
        result = ["Err", ex.args[0]]
    return observation([result, events, slots["self"], slots["origin"], outer, tag, public])
