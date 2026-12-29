"""Observations of a function closing over two nested with environments."""
from dataclasses import dataclass
import json

from assignment_probes import descriptor, value
from probe_results import Probe, bit

LOGICAL = {"&&": "AndAlso", "||": "OrElse", "??": "Coalesce"}
READS = {"read": "Load",
         **{op + "=": f"Logical({name})" for op, name in LOGICAL.items()},
         **{op: f"Expanded({name})" for op, name in LOGICAL.items()}}
OPS = {"delete": "Erase", "=": "Write", **{op: f"Read({mode})" for op, mode in READS.items()}}


@dataclass(frozen=True)
class Case:
    op: str
    scene: str
    old: bool | None
    strict: bool
    proxy: bool

    def input(self):
        return [self.op, self.scene, self.old, self.strict, self.proxy]

    def term(self):
        return f"observe({OPS[self.op]}, {self.scene}, {value(self.old)}, {bit(self.strict)}, {bit(self.proxy)})"

    def __str__(self):
        expr = f"x {self.op} (x = rhs())" if self.op in LOGICAL else self.op
        mode = "strict" if self.strict else "sloppy"
        return f"{expr} {self.scene} old={json.dumps(self.old)} {mode} {'proxy' if self.proxy else 'plain'}"


def cases():
    for op in OPS:
        logical = op.rstrip("=")
        scenes = ["Stable", "Hidden", "Missing", "PrimitiveMask", "EraseAtTable", "EraseAtMarker",
                  "FailTable", "FailMarker"]
        if op == "delete":
            scenes.append("Locked")
        if op not in ("delete", "read"):
            scenes.extend(["HideNext", "RevealNext", "HideRight", "RevealRight", "EraseRight",
                           "AddRight", "FreezeRight", "ClosedRight", "FailRight"])
        for strict in ([False] if op == "delete" else [False, True]):
            for scene in scenes:
                old = True if logical == "&&" else None
                yield Case(op, scene, old, strict, True)
                if scene in ("EraseAtTable", "HideNext", "RevealNext", "EraseRight", "AddRight"):
                    yield Case(op, scene, old, strict, False)
                if logical in LOGICAL and scene in ("FailRight", "HideNext"):
                    yield Case(op, scene, logical == "||", strict, True)


def event(raw):
    if raw in ("has", "right", "delete"):
        return raw.title()
    if isinstance(raw, list) and len(raw) in (2, 3):
        name, receiver, *arg = raw
        ids = {"outer": 0, "inner": 1, "mask": 2, "target": 6}
        if isinstance(receiver, str) and receiver in ids:
            obj = f"Object({ids[receiver]})"
            if name in ("table", "marker", "get") and not arg:
                return f"{name.title()}({obj})"
            if name == "set" and len(arg) == 1:
                return f"Set({obj}, {value(arg[0])})"
    raise ValueError(f"unexpected scope event {raw!r}")


def observation(raw):
    (kind, tag), events, errors, inner, outer, hidden, extensible = raw
    if (kind not in ("ok", "throw") or not isinstance(events, list)
            or errors not in ([], ["TypeError"], ["ReferenceError"])
            or bool(errors) != (tag == "error") or (errors and kind != "throw")):
        raise ValueError("inconsistent scope completion")
    if any(cell is not None and (not isinstance(cell, list) or len(cell) != 5 or cell[0] != "data")
           for cell in (inner, outer)):
        raise ValueError("expected a data property or absence")
    result = ("Ok" if kind == "ok" else "Err") + "(" + value(tag) + ")"
    trace = ", ".join(map(event, events))
    return (f"Observation::mk({result}, [{trace}], [{', '.join(errors)}], {descriptor(inner)}, "
            f"{descriptor(outer)}, {bit(hidden)}, {bit(extensible)})")


def proposal(case):
    """Suggest a result and intermediate heaps. Heather checks every transition."""
    op, scene = case.op, case.scene
    events = []
    hidden = scene in ("Hidden", "RevealNext", "RevealRight")
    extensible = True
    changes = []
    steps = []
    proof = []
    finish = "Refl()"
    mode = READS.get(op)

    def data(v):
        return ["data", v, True, True, True]

    inner = None if scene in ("Missing", "AddRight") else data(case.old)
    if scene == "Locked":
        inner[4] = False
    outer = data(case.old)

    def checkpoint(name, errors=""):
        trace = ", ".join(map(event, events))
        state = f"c.checkpoint({bit(hidden)}, [{trace}], [{errors}])" + "".join(changes)
        steps.append(f"let {name} := {state};")

    def done(v, *, thrown=False, error=None):
        result = ["throw" if thrown or error else "ok", "error" if error else v]
        answer = ("Err" if thrown or error else "Ok") + f"({value(result[1])})"
        checkpoint("last", error or "")
        steps.append(f"apply c.observed({OPS[op]}, {answer}, last);")
        steps.extend(proof)
        steps.append(finish)
        predicted = observation([result, events, [error] if error else [], inner, outer, hidden, extensible])
        head = f"let c := Input::mk({scene}, {value(case.old)}, {bit(case.strict)}, {bit(case.proxy)});"
        return predicted, ["    {", *("        " + line for line in [head, *steps]), "    }"]

    def trap(entry):
        if case.proxy:
            events.append(entry)

    def erase():
        nonlocal inner
        inner = None
        changes.append(".remove(1, x)")

    def resolve():
        nonlocal hidden
        trap("has")
        if inner is None:
            return False
        events.append(["table", "inner"])
        if scene == "FailTable":
            return None
        if scene == "EraseAtTable":
            erase()
        if scene == "PrimitiveMask":
            return True
        events.append(["marker", "mask"])
        if scene == "FailMarker":
            return None
        if scene == "EraseAtMarker":
            erase()
        selected = not hidden
        if scene in ("HideNext", "RevealNext"):
            hidden = scene == "HideNext"
        return selected

    def resolved(s, t, local):
        if local:
            return f"c.inner({s}, {t}, Refl())"
        return f"c.outer({s}, {t}, Refl(), Refl())"

    local = resolve()
    if local is None:
        if mode:
            proof.append(f"rw(c.read_at({mode}, Err(Null), last, Refl()));")
        return done(None, thrown=True)
    checkpoint("selected")
    if op == "delete":
        proof.append(f"rw(c.erase_at({int(local)}, selected, Refl()));")
        if local:
            trap("delete")
            if scene == "Locked":
                return done(False)
            if inner is not None:
                erase()
        else:
            outer = None
            changes.append(".remove(0, x)")
        return done(True)
    hit = resolved("c.start()", "selected", local)
    if op == "=":
        proof.append(f"rw(c.write_at(c.start(), {int(local)}, selected, {hit}));")
    else:
        old = case.old
        if local:
            trap("has")
            if inner is None:
                old = "undefined"
            else:
                trap(["get", "inner"])
        missing = local and inner is None and case.strict
        checkpoint("after", "ReferenceError" if missing else "")
        result = "Err(Object(10))" if missing else f"Ok({value(old)})"
        proof.extend([
            f"have got := c.picked({int(local)}, selected, {result}, after, {hit}, Refl());",
            f"rw(c.read_at({mode}, c.fetched({int(local)}, {result}), after, got));",
        ])
        if missing:
            return done(None, error="ReferenceError")
        logical = op.rstrip("=")
        if (op == "read" or (logical == "??" and old not in (None, "undefined"))
                or (logical == "&&" and old is not True) or (logical == "||" and old is True)):
            return done(old)
        if op in LOGICAL:
            local = resolve()
            checkpoint("again")
            hit = resolved("after", "again", local)
            finish = f"c.write_at(after, {int(local)}, again, {hit}).trans(Refl())"

    events.append("right")
    if scene == "FailRight":
        return done(None, thrown=True)
    if scene in ("HideRight", "RevealRight"):
        hidden = scene == "HideRight"
    if scene in ("EraseRight", "ClosedRight"):
        erase()
        extensible = scene != "ClosedRight"
        if not extensible:
            changes.append(" with { extensible = λ i => ! (i == 1) }")
    if scene == "FreezeRight":
        inner[2] = False
        changes.append(f".install(1, x, DataProperty({value(case.old)}, false, true, true))")
    if scene == "AddRight":
        inner = data(False)
        changes.append(".install(1, x, data(Boolean(false)))")
    if local:
        trap("has")
        if inner is None and case.strict:
            return done(None, error="ReferenceError")
        trap(["set", "inner", "replacement"])
        if (inner is None and extensible) or (inner is not None and inner[2]):
            inner = data("replacement")
            changes.append(".install(1, x, data(Symbol(1)))")
        elif case.strict:
            return done(None, error="TypeError")
    else:
        outer[1] = "replacement"
        changes.append(".install(0, x, data(Symbol(1)))")
    return done("replacement")


def prediction(case):
    return proposal(case)[0]


def certificate(case):
    return proposal(case)[1]


SCOPES = Probe("scopes", "scope", "scope_observations", "ScopeProbe", certificate=certificate)
