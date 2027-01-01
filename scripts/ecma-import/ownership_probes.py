"""Normalize the five observations and propose equations for Heather."""
from dataclasses import astuple

from ownership_cases import Fields, method, value
from probe_results import Probe, bit


ERROR = "Threw(Object(10), [TypeError])"


def cell(x):
    if x is None:
        return "None"
    if not isinstance(x, list):
        raise ValueError("expected a descriptor field cell")
    if len(x) == 4:
        v, w, e, c = x
        return f"Some(DataProperty({value(v)}, {bit(w)}, {bit(e)}, {bit(c)}))"
    if len(x) == 5 and x[0] == "accessor":
        _, get, put, e, c = x
        return f"Some(AccessorProperty({method(get)}, {method(put)}, {bit(e)}, {bit(c)}))"
    raise ValueError("unexpected descriptor field shape")


def description(x):
    if x == "TypeError":
        return ERROR
    if x == "missing":
        return "Returned(Undefined)"
    if not isinstance(x, list) or len(x) != 6:
        raise ValueError("expected six descriptor fields")
    return "Displayed([" + ", ".join(map(cell, x)) + "])"


def truth(x):
    return ERROR if x == "TypeError" else f"Returned(Boolean({bit(x)}))"


def decode(row):
    if not isinstance(row, list) or len(row) != 5:
        raise ValueError("expected five ownership observations")
    a, b, c, obj, reflect = row
    parts = (truth(a), truth(b), truth(c), description(obj), description(reflect))
    return "Observation::mk(" + ", ".join(parts) + ")"


def outcome(case):
    """Finite proposal only. No engine result is needed to produce it."""
    old, action = case.old, case.action
    if action in ("AbsentTrap", "NullTrap"):
        return old
    if action == "Hide":
        return None if old is None or old.configurable and case.open else "TypeError"
    if not isinstance(action, Fields):
        return "TypeError"
    new = action.complete()
    if old is None:
        return new if case.open and new.configurable else "TypeError"
    if old.configurable:
        return new if new.configurable else "TypeError"
    # Frozen values and both accessor identities must agree. For a
    # non-configurable writable data property only the value can vary.
    if old.writable and new.writable and not new.configurable and new.enumerable == old.enumerable:
        return new
    return new if old == new else "TypeError"


def answer(case):
    result = outcome(case)
    if result == "TypeError":
        return ["TypeError"] * 5
    if result is None:
        return [False, False, False, "missing", "missing"]
    cells = [None if x is None else [x, True, True, True] for x in astuple(result)]
    return [True, True, result.enumerable, cells, cells]


def predict(case):
    return decode(answer(case))


def certificate(case):
    proof = case.action.legal() if isinstance(case.action, Fields) else "()"
    return [f"    {{ evaluate(b, {case.script()}, {proof}) }}"]


PROBE = Probe("ownership_checked", "ownership", "ownership_observation", "Ownership",
              "(b: Base)", certificate=certificate)
