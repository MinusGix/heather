"""Both operand references and both conversions, observed through real comparisons."""
from dataclasses import dataclass
from itertools import product

from equality_probes import TYPES, observation, operand
from key_probes import reply
from probe_results import Probe, bit

OPERATORS = {"<": "Lt", ">": "Gt", "<=": "Le", ">=": "Ge"}


def opposite(observed):
    for old, new in (("true", "false"), ("false", "true")):
        prefix = f"Observation::mk(Ok(Boolean({old})), "
        if observed.startswith(prefix):
            return f"Observation::mk(Ok(Boolean({new})), " + observed[len(prefix):]
    return None


CORE = Probe("orderings", "ordering", "order_observations", "KeyProbe", "(policy: NumericText::Policy)",
             counterproposal=opposite)
WEB = Probe("web_orderings", "web_ordering", CORE.module, CORE.namespace, CORE.parameters, counterproposal=opposite)


def slot(tag):
    if tag == "fail-evaluation":
        return "FailEvaluation"
    if tag == "fail-read":
        return "FailRead"
    return f"Given({operand(tag)})"


def instruction(tag):
    if tag.startswith("call-") and not tag.startswith("call-throw"):
        return f"Method(Ok({operand(tag[5:])}))"
    return reply(tag)


@dataclass(frozen=True)
class Case:
    op: str
    left: str
    right: str
    replies: tuple[str, ...] = ()

    def input(self):
        return [self.op, self.left, self.right, self.replies]

    def term(self):
        web = "all" in (self.left, self.right)
        if web:
            # Only the installed symbol getter intercepts a read on the
            # collection. Keep both conversions on that path.
            if ("proxy" in (self.left, self.right) or len(self.replies) < (self.left, self.right).count("all")
                    or any(r in ("undefined", "null") for r in self.replies)):
                raise ValueError("an own hook must handle each collection conversion")
        return (f"relation(policy, {bit(web)}, {OPERATORS[self.op]}, {slot(self.left)}, "
                f"{slot(self.right)}, [{', '.join(map(instruction, self.replies))}])")

    def __str__(self):
        suffix = f" with {ascii(self.replies)}" if self.replies else ""
        return f"{ascii(self.left)} {self.op} {ascii(self.right)}{suffix}"


def both(a, b, replies=()):
    for op in OPERATORS:
        yield Case(op, a, b, replies)
        if a != b:
            yield Case(op, b, a, replies)


def cases():
    # Include two different object identities in the Object/Object cell.
    for op, a, b in product(OPERATORS, TYPES, TYPES):
        if a == b == "proxy":
            yield Case(op, a, "object", ("call-3n", "call-1n"))
            yield Case(op, "object", a, ("call-3n", "call-1n"))
        else:
            yield Case(op, a, b, ("call-0n",) if "proxy" in (a, b) else ())

    for a, b in [
            ("zero", "negzero"), ("inf", "negative-inf"), ("inf", "inf"), ("negative-inf", "negative-inf"),
            ("inf", "1n"), ("negative-inf", "-1n"), ("nan", "1n"), ("nan", "nan"), ("nan", "negative-inf"),
            ("inf", "s:Infinity"), ("negzero", "s:-0"), ("false", "s: \t"), ("null", "s:0"),
            ("3n", "s:10"), ("s:10", "s:2"), ("s:2", "3n"), ("s:10", "s:1"), ("s:\\", "s:\0"),
            ("s:\ud800\udc00", "s:\ue000"), ("s:\ud800", "s:\ud800\udc00"), ("s:\udfff", "s:\ud800"),
            ("s:\0a", "s:\0b"), ("s:\uffff", "s:\0"), ("s:\u00e9", "s:e\u0301"),
            ("1n", "s:1.0"), ("1n", "s:1e0"), ("16n", "s:0x10"), ("-1n", "s: -1\ufeff"),
            ("1n", "s:0b10"), ("0n", "s:0_0"), ("0n", "s:\ud800"), ("0n", "s:-0"), ("0n", "s:0b")]:
        yield from both(a, b)

    for failure in ("fail-evaluation", "fail-read"):
        yield from both(failure, "proxy", ("call-throw",))
        yield from both(failure, "symbol")
    yield from both("fail-evaluation", "fail-read")
    for instructions in [
            ("call-1n", "call-3n"), ("call-s:10", "call-s:2"), ("call-1n", "call-s:1.0"),
            ("call-symbol", "call-throw"), ("read-throw",), ("call-throw-symbol",),
            ("call-object",), ("false",), ("call-false", "read-throw"), ("call-undefined", "call-throw"),
            ("undefined", "call-3n", "call-1n"), ("null", "call-object", "call-3n", "call-1n"),
            ("call-1n", "undefined", "call-object", "call-3n"), ("call-1n", "null", "false", "read-throw"),
            ("call-1n", "undefined", "call-object", "call-object")]:
        yield from both("proxy", "object", instructions)
    for instructions in [("read-throw",), ("call-throw-symbol",), ("call-symbol",)]:
        yield from both("proxy", "symbol", instructions)

    # Change only how the string is produced. Include invalid integer
    # strings on either side of 1, equal to 1 as a Number, a valid
    # binary integer and a string which is invalid for both grammars.
    for text in ("1.0", "1.5", "-1.0", "1e0", "Infinity", "0b1", "1_0"):
        value = "s:" + text
        method = "call-" + value
        yield from both("1n", "proxy", (method,))
        yield from both("1n", "proxy", ("undefined", method))
        yield from both("1n", "proxy", ("undefined", "call-object", method))
        yield from both(value, "proxy", ("call-1n",))
        if value not in ("s:1.0", "s:1e0"):
            yield from both("1n", value)


def browser_cases():
    for other in ("null", "undefined", "empty", "0n", "symbol", "negzero", "false", "s:10"):
        yield from both(other, "all", ("call-s:0",))
    for other, hook in [("symbol", "call-throw"), ("0n", "call-symbol"), ("1n", "read-throw"),
                        ("null", "call-object"), ("s:1.0", "call-1n")]:
        yield from both(other, "all", (hook,))
    yield from both("1n", "all", ("call-s:1.0",))
    yield from both("1n", "all", ("call-s:1.5",))
    yield from both("all", "all", ("call-3n", "call-1n"))
