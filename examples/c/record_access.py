"""Propose an ordered data trace for a decoded record function.

Heather checks the entire list against the x86 instruction semantics. In
particular two logical field assignments can occupy one hardware store.
"""

from dataclasses import asdict, dataclass, replace

from field_checks import refuses
from k1 import require


@dataclass(frozen=True)
class Event:
    kind: str
    base: str
    offset: int
    width: int

    def term(self):
        addr = f"Act::moved(v.gpr.{self.base}, bv({self.offset}, 64))"
        return f"Straight::Access::{self.kind}(Range::mk({addr}, {self.width}))"


def fields(s):
    if s.vector:
        x = s.ops[0]
        yield Event("write", x.base, x.at, 16)
    else:
        for u in s.ops:
            if u.op != "mov":
                yield Event("read", u.base, u.at, u.width)
            yield Event("write", u.base, u.at, u.width)


def trace(s):
    return [asdict(e) for e in [*fields(s), Event("read", "rsp", 0, 8)]]


def terms(xs):
    return "[\n            " + ",\n            ".join(e.term() for e in xs) + "]"


def report(s):
    orig = s.original
    if s.vector:
        evidence = f"""λ own v h us => ⟨Straight::finished(stage(v), due(v)), Straight::finish(placed(v, us)), Refl(),
            issue(own.using({orig}::features), v, h)⟩"""
    else:
        evidence = f"PathWith::report(path.using({orig}::features), requests)"
    return f"""    fn events(v: View) → List<Straight::Access> {{
        {terms(fields(s))}
    }}

    theorem requests(v: View): Straight::Data({orig}::lines, v, events(v)) {{
        λ us => by c_requests(us)
    }}

    theorem report: Reported({s.abi}, {orig}::features, {orig}::lines, body, events) {{
        {evidence}
    }}"""


def mistakes(s):
    x, *xs = fields(s)
    yield "width", [replace(x, width=x.width + 1), *xs]
    yield "address", [replace(x, offset=x.offset + 1), *xs]
    yield "missing", xs
    yield "extra", [replace(x, kind="read"), x, *xs]
    if xs and x != xs[0]:
        yield "order", [xs[0], x, *xs[1:]]
    if s.vector:
        yield "scalar", [replace(x, width=8), replace(x, offset=x.offset + 8, width=8)]


def controls(out, samples, imports):
    bad = ["import self::objects;", imports]
    goals = []
    for s in samples:
        bad.append(f"namespace C::Object::Effect::{s.label} {{")
        for key, xs in mistakes(s):
            goal = f"access_{key}_{s.label}"
            goals.append(goal)
            bad.append(f"""    theorem {goal}(v: View):
        Straight::Data({s.original}::lines, v, {terms(xs)})
    {{
        λ us => by c_requests(us)
    }}""")
        bad.append("}")
    errors = refuses(out / "wrong_requests.hthr", "\n".join(bad) + "\n", goals, marker="c_requests")
    require(all("check access order, width, address and return read" in error for error in errors), errors)
    print("  rejected", len(goals), "incorrect data traces", flush=True)
    return goals
