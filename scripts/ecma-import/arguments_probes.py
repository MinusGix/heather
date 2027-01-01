"""Normalize engine data and propose proof terms for the same observations."""
import re

from arguments_cases import action
from arguments_predictions import answer, proposal, start
from probe_results import Probe, bit


def value(v):
    if v == "u":
        return "Undefined"
    if not isinstance(v, str) or not re.fullmatch(r"0|[1-9][0-9]{0,5}", v):
        raise ValueError("expected a small non-negative BigInt or undefined")
    return f"number({v})"


def method(flag, identity):
    return f"Some({identity})" if bit(flag) == "true" else "None"


def cell(d):
    if d is None:
        return "None"
    if isinstance(d, list) and len(d) == 4:
        v, w, e, c = d
        return f"Some(DataProperty({value(v)}, {bit(w)}, {bit(e)}, {bit(c)}))"
    if isinstance(d, list) and len(d) == 5 and d[0] == "accessor":
        _, g, p, e, c = d
        return f"Some(AccessorProperty({method(g, 4)}, {method(p, 5)}, {bit(e)}, {bit(c)}))"
    raise ValueError("expected a data or accessor property, or null")


def flags(xs):
    if not isinstance(xs, list):
        raise ValueError("expected edit outcomes")
    return "[" + ", ".join(map(bit, xs)) + "]"


def decode(row):
    if not isinstance(row, list) or len(row) != 9:
        raise ValueError("expected nine arguments observations")
    before, edits, during, snapshot, after, ok, last, public, other = row
    fields = (value(before), flags(edits), value(during), cell(snapshot), value(after),
              bit(ok), value(last), cell(public), cell(other))
    return "Some(Report::mk(" + ", ".join(fields) + "))"


def predict(case):
    return decode(answer(case))


def point(p):
    own = cell(p.cell.row() if p.cell else None)
    other = cell(p.other.row() if p.other else None)
    link = "None" if p.link is None else f"Some({p.link})"
    return f"Point::mk({value(p.x)}, {own}, {link}, {other})"


def prepare(call):
    f = start(call)
    source = "()" if f.link is None else "⟨Refl(), Refl(), Refl()⟩"
    return [
        f"    theorem {call.name()}(b: Base): Setup(b, {call.terms()}, {point(f)}) {{",
        f"        start_at(b, {call.terms()}, {call.index}, {point(f)}, by decide, Refl(),",
        "            Refl(), by decide, Refl(), Refl(), Refl(), ⟨Refl(), Refl()⟩,",
        f"            {source}, Refl(), Refl())",
        "    }",
    ]


def prelude(cases):
    for call in dict.fromkeys(case.call for case in cases):
        yield from prepare(call)


def getter(p):
    return "Refl()" if p.cell and p.cell.get else "()"


def allowed(p):
    setter = "Refl()" if p.cell and p.cell.put else "()"
    return f"⟨Refl(), {setter}⟩"


def certificate(case):
    points, oks, (ok, end) = proposal(case)
    first, mid = points[0], points[-1]
    actions = list(map(action, case.edits))
    proof = f"stop({point(mid)})"
    for i in reversed(range(len(oks))):
        tail = ", ".join(actions[i + 1:])
        valid = allowed(points[i]) if case.edits[i] == "put" else "()"
        proof = (f"advance({point(points[i])}, {actions[i]}, {bit(oks[i])}, {point(points[i + 1])}, "
                 f"[{tail}], {flags(oks[i + 1:])}, {point(mid)}, {valid}, Refl(), {proof})")
    return [
        "    {",
        f"        evaluate(b, {case.call.terms()}, [{', '.join(actions)}], {bit(case.away)},",
        f"            {point(first)}, {flags(oks)}, {point(mid)}, {bit(ok)}, {point(end)},",
        f"            {case.call.name()}(b), {getter(first)}, {proof}, {getter(mid)}, {allowed(mid)}, Refl())",
        "    }",
    ]


PROBE = Probe("arguments_checked", "arguments", "argument_slot", "ArgumentTrial",
              "(b: Base)", certificate=certificate, prelude=prelude)
