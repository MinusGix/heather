"""Observe the same program against released and proposed private element rules."""
from collections import Counter
from dataclasses import dataclass, replace

from probe_results import Probe, bit, prove


STAGES = Probe("stages", "stage", "proposal_observations", "StageProbe")
HANDLERS = ("Plain", "AlreadyRevoked", "Missing", "NullTrap", "NotCallable", "GetThrows", "CallThrows",
            "Honest", "AlwaysTrue", "AlwaysFalse", "Truthy", "Falsy", "CloseTrue", "CloseFalse",
            "RevokeGet", "RevokeCall")
QUERIES = ("AskObject", "AskReflect")


@dataclass(frozen=True)
class Case:
    handler: str
    open: bool
    action: str
    effect: str = "Once"
    proposed: bool = False

    def input(self):
        return [self.handler, self.open, self.action, self.effect]

    def record(self):
        return f"Input::mk({self.handler}, {bit(self.open)}, {self.action}, {self.effect})"

    def term(self):
        return f"observe({bit(self.proposed)}, {self.record()})"

    def __str__(self):
        return " ".join(["proposal" if self.proposed else "2026", self.handler,
                         "open" if self.open else "closed", self.action, self.effect])


def cases():
    for handler in HANDLERS:
        for open_ in (True, False):
            for action in (*QUERIES, "Methods", "Fields", "Both", "Uninitialized"):
                yield Case(handler, open_, action)
    for handler in ("Plain", "Honest", "Missing", "GetThrows", "RevokeCall"):
        for action in ("Fields", "Both"):
            for effect in ("CloseFirst", "CloseSecond", "FailFirst", "FailSecond"):
                yield Case(handler, True, action, effect)
    # Perform a second query or stamp on the very same object and names.
    for handler in ("Plain", "Honest", "RevokeGet", "RevokeCall", "CloseFalse"):
        for action in (*QUERIES, "Methods", "Fields", "Both"):
            yield Case(handler, True, action, "Twice")


def value(x):
    if type(x) is bool:
        return f"Boolean({bit(x)})"
    for i, name in enumerate(("target", "proxy", "handler")):
        if x == name:
            return f"Object({i})"
    raise ValueError(f"unknown object tag {x!r}")


def sequence(xs, render):
    if type(xs) is not list:
        raise ValueError("expected a list")
    return "[" + ", ".join(map(render, xs)) + "]"


def event(e):
    match e:
        case ["Again"]:
            return "Again"
        case ["Lookup", "isExtensible", r]:
            return f'Lookup(StringKey(JSString::ascii("isExtensible")), {value(r)})'
        case ["Trap", r, args]:
            return f"Trap({value(r)}, {sequence(args, value)})"
        case ["Init", i, r] if type(i) is int and i in (0, 1):
            return f"Init({i}, {value(r)})"
        case _:
            raise ValueError(f"unknown event {e!r}")


def observation(row):
    result, events, open_, revoked, names = row
    if len(names) != 4:
        raise ValueError("expected four membership bits")
    errors = "[]"
    if result == "TypeError":
        answer, errors = "Err(Object(10))", "[TypeError]"
    elif result is None:
        answer = "Err(Null)"
    else:
        answer = f"Ok({value(result)})"
    return (f"Observation::mk({answer}, {sequence(events, event)}, {errors}, {bit(open_)}, "
            f"{bit(revoked)}, {sequence(names, bit)})")

class Throw(Exception):
    pass


def prediction(case, checkpoints=None):
    """Untrusted witness for both versions, including outcomes seen on no engine."""
    handler = case.handler
    obj = "target" if handler == "Plain" else "proxy"
    events = []
    names = [False] * 4
    open_ = case.open
    revoked = handler == "AlreadyRevoked"

    def query():
        nonlocal open_, revoked
        if obj == "target":
            return open_
        if revoked:
            raise Throw("TypeError")
        events.append(["Lookup", "isExtensible", "handler"])
        if handler == "GetThrows":
            raise Throw(None)
        if handler == "NotCallable":
            raise Throw("TypeError")
        if handler in ("Missing", "NullTrap"):
            return open_
        if handler == "RevokeGet":
            revoked = True
        events.append(["Trap", "handler", ["target"]])
        if handler == "CallThrows":
            raise Throw(None)
        if handler == "RevokeCall":
            revoked = True
        if handler in ("CloseTrue", "CloseFalse"):
            open_ = False
        if ((handler in ("Truthy", "AlwaysTrue", "CloseTrue") and not open_)
                or (handler in ("Falsy", "AlwaysFalse", "CloseFalse") and open_)):
            raise Throw("TypeError")
        return open_

    def admit(i):
        if (case.proposed and not query()) or names[i]:
            raise Throw("TypeError")
        names[i] = True
        if checkpoints is not None:
            # A repeated stamp cannot get past its first duplicate.
            # A successful admission implies the target remains extensible.
            checkpoints.append((sequence(events, event), bit(revoked)))

    def one():
        nonlocal open_
        if case.action in QUERIES:
            return query()
        if case.action in ("Both", "Methods"):
            admit(0)
            names[1] = True  # The second declaration shares the method check.
        if case.action == "Uninitialized":
            admit(2)
        if case.action in ("Both", "Fields"):
            for i, when in enumerate(("First", "Second")):
                events.append(["Init", i, obj])
                if case.effect == "Close" + when:
                    open_ = False
                if case.effect == "Fail" + when:
                    raise Throw(None)
                admit(2 + i)
        return obj

    try:
        if case.effect == "Twice":
            one()
            events.append(["Again"])
        answer = one()
    except Throw as error:
        answer, = error.args
    return observation([answer, events, open_, revoked, names])


def certificate(case):
    """Give each successful proposed prefix a concrete heap to reduce from."""
    steps = []
    if case.proposed and case.action in ("Methods", "Fields", "Both"):
        prediction(case, steps)
    if not steps:
        return ["    { Refl() }"]
    fs = "[]" if case.action == "Methods" else "fields"
    lines = [f"let c := {case.record()};", "let rt := runtime(c);", "let o := receiver(c.handler);"]
    ms, state = "[]", "initial(c)"
    if case.action == "Fields":
        lines.append("have prefix := rt.no_methods(o, fields, initial(c));")
    else:
        trace, revoked = steps.pop(0)
        ms, state = "methods", "installed"
        lines += [f"let t := change(initial(c), State::mk({trace}, [], {revoked}));",
                  "let installed := with_methods(c, t);",
                  f"have prefix := start_fields(rt, o, {fs}, initial(c), t, installed, Refl(), Refl());"]
    rest, proof = fs, "prefix"
    for (trace, revoked), key, rest in zip(steps, ("x", "y"), ("[fy]", "[]")):
        name = f"after_{key}"
        lines += [f"let {name} := with_field(c, {state}, {key}, {trace}, {revoked});",
                  f"have {key}_ok := next_field(rt, o, f{key}, {rest}, {state}, {name}, Refl());"]
        state, proof = name, f"{proof}.trans({key}_ok)"
    lines += [f"have ran := resume(c, {ms}, {fs}, {rest}, {state}, Refl(), {proof});", "rw(ran);", "Refl()"]
    return ["    {", *("        " + line for line in lines), "    }"]


def compare(inputs, observations, replay):
    # Every engine sees the same inputs, with no version switch in JS.
    # Prove both predictions. Prove inequalities against all alternatives,
    # including the other model where the engines have not implemented it.
    answers = {}
    differences = {}
    scores = {engine: Counter() for engine in observations}
    if not inputs or len(inputs) != len(set(inputs)) or any(c.proposed for c in inputs):
        raise ValueError("expected distinct nonempty inputs")
    if not scores or any(len(rows) != len(inputs) for rows in observations.values()):
        raise ValueError("expected one answer per input from each engine")
    split = 0
    for i, case in enumerate(inputs):
        versions = (case, replace(case, proposed=True))
        old, new = map(prediction, versions)
        split += old != new
        alternatives = dict.fromkeys([old, new, *(rows[i] for rows in observations.values())])
        for key, answer in zip(versions, (old, new), strict=True):
            answers[key] = answer
            for other in alternatives:
                if answer != other:
                    differences[key, other] = None
        for engine, rows in observations.items():
            scores[engine][rows[i] == old, rows[i] == new] += 1
    prove(replace(STAGES, certificate=certificate), list(answers.items()), list(differences), replay)
    print(f"Proved {len(differences)} inequalities. {split}/{len(inputs)} programs distinguish the two rules.")
    for engine, totals in scores.items():
        print(f"{engine}: {totals[True, True]} both, {totals[True, False]} 2026 only, "
              f"{totals[False, True]} proposal only, {totals[False, False]} neither")
        for case, answer in zip(inputs, observations[engine], strict=True):
            if answer not in (answers[case], answers[replace(case, proposed=True)]):
                print(f"  FAIL {case.input()}: {answer}")
    return sum(counts[False, False] for counts in scores.values())
