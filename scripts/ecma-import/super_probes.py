"""Translate observations of super member access to closed data for Heather."""
from dataclasses import dataclass
import json

from assignment_probes import OPS as ASSIGN, value as primitive
from probe_results import Probe, bit

SUPER = Probe("super_members", "super", "super_observations", "SuperProbe", "(digits: DecimalFormat)")
OPS = {"read": "Load", "delete": "Erase", **ASSIGN, "=": "Write"}
FORMS = ("Named", "TextKey", "Token", "ViaText", "ViaToken")


@dataclass(frozen=True)
class Case:
    op: str
    form: str
    scene: str
    old: bool | None
    strict: bool

    def input(self):
        return [self.op, self.form, self.scene, self.old, self.strict]

    def term(self):
        return f"observe(digits, {OPS[self.op]}, {self.form}, {self.scene}, {primitive(self.old)}, {bit(self.strict)})"

    def __str__(self):
        return f"{self.op} {self.form} {self.scene} old={json.dumps(self.old)} {'strict' if self.strict else 'sloppy'}"


def cases():
    for op in OPS:
        reads = op not in ("delete", "=")
        writes = op in ASSIGN
        old = True if op == "&&=" else None
        for form in FORMS:
            scenes = ["Stable", "EveryStep", "BeforeSuper", "NullBase"]
            if form == "ViaText":
                scenes.extend(["AtIndex", "AtConversion", "FromNull", "ToNull", "FailIndex",
                               "FailConversion", "BeforeSuperFail"])
                if reads:
                    scenes.extend(["AtGetter", "FailGetter"])
                if writes:
                    scenes.extend(["AtRight", "FailRight", "FailSetter"])
            if writes and form in ("ViaText", "Named"):
                scenes.append("NoSetter")
            for scene in scenes:
                yield Case(op, form, scene, old, True)
                if scene in ("EveryStep", "NoSetter"):
                    yield Case(op, form, scene, old, False)
            if reads and writes:
                # This value must skip the right side, even a throwing one.
                yield Case(op, form, "EveryStep", op == "||=", True)
                if form == "ViaText":
                    yield Case(op, form, "FailRight", op == "||=", True)


def value(raw):
    if isinstance(raw, str):
        names = {"undefined": "Undefined", "receiver": "Object(6)", "home": "Object(5)", "key": "Object(7)",
                 "replacement": "Symbol(2)", "token": "Symbol(1)", "error": "Object(20)"}
        if raw in names:
            return names[raw]
        if raw in ("string", "default", "number"):
            return f'Str(JSString::ascii("{raw}"))'
        raise ValueError(f"unrecognized super observation {raw!r}")
    return primitive(raw)


def event(item):
    if item in ("index", "right"):
        return item.title()
    if isinstance(item, list):
        if len(item) == 3 and item[0] == "convert" and isinstance(item[2], list):
            args = ", ".join(map(value, item[2]))
            return f"Convert({value(item[1])}, [{args}])"
        if len(item) >= 2 and type(item[1]) is int:
            if len(item) == 3 and item[0] == "get" and 10 <= item[1] < 15:
                return f"Getter({item[1]}, {value(item[2])})"
            if len(item) == 4 and item[0] == "set" and 15 <= item[1] < 20:
                return f"Setter({item[1]}, {value(item[2])}, {value(item[3])})"
    raise ValueError(f"unrecognized super event {item!r}")


def observation(raw):
    (kind, tag), events, errors, parent = raw
    if (kind not in ("ok", "throw") or not isinstance(events, list)
            or errors not in ([], ["TypeError"], ["ReferenceError"])
            or bool(errors) != (tag == "error") or (errors and kind != "throw")):
        raise ValueError("unexpected super completion")
    if parent is not None and not (type(parent) is int and 0 <= parent < 5):
        raise ValueError("unknown home object prototype")
    outcome = ("Ok" if kind == "ok" else "Err") + "(" + value(tag) + ")"
    trace = ", ".join(map(event, events))
    base = "None" if parent is None else f"Some({parent})"
    return f"Observation::mk({outcome}, [{trace}], [{', '.join(errors)}], {base})"


def prediction(case):
    """Propose a trace using the schedule in SuperContext::logical_at and its siblings.

    These proposals all need proofs, even when every shell produces another trace.
    """
    events = []
    scene, op = case.scene, case.op
    parent = None if scene in ("NullBase", "FromNull") else 0

    def move(stage, target):
        nonlocal parent
        if scene in (stage, "EveryStep"):
            parent = target

    def finish(value):
        return observation([["ok", value], events, [], parent])

    def throw(name=None):
        return observation([["throw", "error" if name else None], events, [name] if name else [], parent])

    if scene in ("BeforeSuper", "BeforeSuperFail"):
        return throw("ReferenceError")
    if case.form != "Named":
        events.append("index")
        move("AtIndex", 1)
        if scene == "FailIndex":
            return throw()
        if scene == "FromNull":
            parent = 1
        if scene == "ToNull":
            parent = None
    base = parent
    if op == "delete":
        return throw("ReferenceError")
    if op == "=":
        events.append("right")
        move("AtRight", 4)
        if scene == "FailRight":
            return throw()
    if base is None:
        return throw("TypeError")
    if case.form in ("ViaText", "ViaToken"):
        events.append(["convert", "key", ["string"]])
        move("AtConversion", 2)
        if scene == "FailConversion":
            return throw()
    if op != "=":
        events.append(["get", 10 + base, "receiver"])
        move("AtGetter", 3)
        if scene == "FailGetter":
            return throw()
        # Only null and Booleans are used as old values.
        if (op == "read" or (op == "??=" and case.old is not None) or (op == "&&=" and not case.old)
                or (op == "||=" and case.old)):
            return finish(case.old)
        events.append("right")
        move("AtRight", 4)
        if scene == "FailRight":
            return throw()
    if scene == "NoSetter":
        return throw("TypeError") if case.strict else finish("replacement")
    events.append(["set", 15 + base, "receiver", "replacement"])
    return throw() if scene == "FailSetter" else finish("replacement")
