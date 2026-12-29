"""All eight types, scripted conversion hooks and actual HTMLAllCollections."""
from dataclasses import dataclass
from itertools import product

from key_probes import argument, observation as decode, reply
from numeric_probes import Case as Text
from probe_results import Probe, bit

OPERATORS = {"==": "Loose", "!=": "Negated", "===": "Strict", "!==": "StrictNegated"}
TYPES = ("undefined", "null", "false", "negzero", "0n", "empty", "symbol", "proxy")
EXTRA = {"all": "Object(0)", "distinct": "Symbol(2)", "zero": "Number(JSNumber::zero(false))",
         "negzero": "Number(JSNumber::zero(true))", "one": "Number(JSNumber::one)", "nan": "Number(JSNumber::nan)",
         "inf": "Number(Inf(false, ()))", "negative-inf": "Number(Inf(true, ()))",
         "0n": "BigInt(0)", "1n": "BigInt(1)", "2n": "BigInt(2)", "3n": "BigInt(3)",
         "-1n": "BigInt(-1)", "16n": "BigInt(16)"}


def operand(tag):
    if tag.startswith("s:"):
        return f"Str({Text(tag[2:]).string()})"
    if tag in EXTRA:
        return EXTRA[tag]
    return argument(tag)


def observation(raw):
    encoded = decode(raw)
    if raw[0][0] == "ok" and raw[0][1] not in ("true", "false"):
        raise ValueError("comparison returned a non-Boolean")
    return encoded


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
        if web and ("proxy" in (self.left, self.right) or len(self.replies) != 1
                    or self.replies[0] in ("undefined", "null")):
            raise ValueError("use only the collection and its own conversion hook")
        return (f"equality(policy, {bit(web)}, {OPERATORS[self.op]}, {operand(self.left)}, "
                f"{operand(self.right)}, [{', '.join(map(reply, self.replies))}])")

    def __str__(self):
        suffix = f" with {', '.join(self.replies)}" if self.replies else ""
        return f"{ascii(self.left)} {self.op} {ascii(self.right)}{suffix}"


def certificate(case):
    # Avoid reducing the 53-bit significand and the denominator of 1
    # to successors in the reference kernel. The final Refl still
    # checks the proposed result, including the absence of effects.
    pair = {case.left, case.right}
    loose = case.op in ("==", "!=")
    if pair == {"one"} and case.op == "!==":
        return ["    { rw(self_inequality(policy, Number(JSNumber::one))); Refl() }"]
    theorem = None
    if pair == {"one"} or (loose and pair == {"one", "true"}):
        theorem = "one_as_number"
    if loose and (pair == {"1n", "one"} or pair == {"1n", "true"}):
        theorem = "one_as_integer"
    if not theorem:
        return ["    { Refl() }"]
    expr = "! b" if case.op.startswith("!") else "b"
    observed = "false" if case.op.startswith("!") else "true"
    return [f"    {{ have exact: {case.term()} = Observation::mk(Ok(Boolean({observed})), [], []) :=",
            f"          cong_fn(λ (b: Bool) => Observation::mk(Ok(Boolean({expr})), [], []), {theorem});",
            "      rw(exact); Refl() }"]


CORE = Probe("equalities", "equality", "loose_observations", "KeyProbe", "(policy: NumericText::Policy)", certificate)
WEB = Probe("web_equalities", "web_equality", CORE.module, CORE.namespace, CORE.parameters, certificate)


def orders(a, b, replies=(), operators=OPERATORS):
    for op in operators:
        yield Case(op, a, b, replies)
        if a != b:
            yield Case(op, b, a, replies)


def cases():
    for op, a, b in product(OPERATORS, TYPES, TYPES):
        yield Case(op, a, b, ("call-throw-symbol",) if "proxy" in (a, b) else ())
    for a, b in [
            ("symbol", "distinct"), ("proxy", "object"), ("true", "one"), ("true", "1n"), ("one", "1n"),
            ("one", "one"), ("zero", "negzero"), ("nan", "nan"), ("nan", "s:NaN"),
            ("negative-inf", "s:-Infinity"), ("inf", "s:Infinity"), ("inf", "1n"), ("nan", "0n"),
            ("0n", "s:-0"), ("false", "s: \t"), ("negzero", "s:-0"), ("negzero", "s:0.0"),
            ("1n", "s: 1\ufeff"), ("-1n", "s:-1"), ("16n", "s:0x10"), ("1n", "s:1.0"),
            ("1n", "s:1e0"), ("0n", "s:0_0"), ("0n", "s:0b"), ("0n", "s:\ud800")]:
        yield from orders(a, b)
    for scalar, instructions in [
            ("true", ("call-throw-symbol",)), ("false", ("read-throw",)), ("empty", ("call-throw",)),
            ("false", ("call-empty",)), ("false", ("call-null",)), ("false", ("call-false",)),
            ("false", ("call-undefined",)), ("symbol", ("call-symbol",)), ("0n", ("call-empty",)),
            ("symbol", ("call-object",)), ("empty", ("false",)), ("false", ("object",)),
            ("false", ("undefined", "call-empty", "call-throw")),
            ("symbol", ("null", "call-object", "call-symbol")),
            ("negzero", ("undefined", "false", "read-throw")),
            ("false", ("undefined", "call-object", "call-object")),
            ("empty", ("undefined", "call-throw-symbol", "call-empty")),
            ("0n", ("null", "call-object", "call-throw"))]:
        yield from orders(scalar, "proxy", instructions)


def browser_cases():
    for other in ("all", "object", "undefined", "null", "false", "true", "0n", "negzero", "empty", "symbol"):
        yield from orders(other, "all", ("call-throw-symbol",))
    for scalar, hook in [("false", "call-empty"), ("true", "read-throw"), ("symbol", "call-symbol"),
                         ("empty", "call-object"), ("0n", "call-false")]:
        yield from orders(scalar, "all", (hook,), ("==", "!="))
