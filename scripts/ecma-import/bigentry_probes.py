"""Inputs and trace decoder for BigInt coercions. No engine error messages."""
from dataclasses import dataclass
from itertools import product
import re

from probe_results import Probe, bit
from wrapper_probes import VALUES as PRIMITIVES


VALUES = {
    **PRIMITIVES, "-1n": "BigInt(-1)", "2n": "BigInt(2)", "-3n": "BigInt(-3)",
    **{f"str:{s}": f'Str(JSString::ascii("{s}"))' for s in ("", "1", "-5", " 0x10 ", "1n", "1.5")},
}
EDGES = {
    "-0.5": "HalfBit(true)", "0.5": "HalfBit(false)", "-1": "MinusOne",
    "-1.5": "ThreeHalves(true)", "1.5": "ThreeHalves(false)",
    "max": "LastIndex", "past": "TooWide",
}
WIDTHS = {"true": "OneBit", "1": "OneBit", **EDGES}
HOOKS = {"get": "GetThrows", "call": "CallThrows", "bad": "BadHook", "self": "Self"}
EVENTS = {"get-bits": "ReadBits", "run-bits": "RunBits", "get-value": "ReadValue", "run-value": "RunValue",
          "invalid": "InvalidEvent"}
OPERATIONS = {"builtin": "Builtin", "construct": "Construct", "signed": "method(true)", "unsigned": "method(false)",
              "int64": "fixed(true)", "uint64": "fixed(false)"}
ERRORS = {"get": "GetFailure", "call": "CallFailure",
          **{s: f"Raised({s})" for s in ("TypeError", "RangeError", "SyntaxError")}}
UNUSED = ("direct", "undefined")


def scalar(tag):
    if tag in EDGES:
        return f"Number(number({EDGES[tag]}))"
    return VALUES[tag]


def hook(spec):
    match spec:
        case ("direct", v): return f"Direct({scalar(v)})"
        case ("return", v): return f"Return({scalar(v)})"
        case (kind,): return HOOKS[kind]
    raise ValueError(f"invalid hook {spec}")


@dataclass(frozen=True)
class Case:
    op: str
    bits: tuple
    value: tuple

    def input(self):
        return [self.op, self.bits, self.value]

    def term(self):
        return f"observe(base, p, {OPERATIONS[self.op]}, {hook(self.bits)}, {hook(self.value)})"


def variants(tags):
    return [*product(("direct", "return"), tags), *((kind,) for kind in HOOKS)]


def cases():
    values = variants(VALUES)
    for op in ("builtin", "construct", "int64", "uint64"):
        for value in values:
            yield Case(op, UNUSED, value)
    for op in ("signed", "unsigned"):
        for width, value in product(("0", "1"), values):
            yield Case(op, ("return", width), value)
        for bits in product(("direct", "return"), EDGES):
            for value in (("return", "1n"), ("return", "1"), ("get",), ("call",)):
                yield Case(op, bits, value)
        # Cross invalid widths with both successful and throwing second
        # hooks. Neither getter nor call is permitted after abrupt exit.
        for bits in variants(("undefined", "null", "false", "true", "-0", "NaN",
                              "Infinity", "-Infinity", "symbol", "1n")):
            for value in (("return", "-3n"), ("get",), ("call",)):
                yield Case(op, bits, value)


def observation(row):
    if type(row) is not list or len(row) != 2:
        raise ValueError("expected a BigInt result or error and an event list")
    tag, events = row
    if (type(tag) is not str or type(events) is not list or
            any(type(e) is not str or e not in EVENTS for e in events)):
        raise ValueError("invalid result or event list")
    if tag in ERRORS:
        answer = ERRORS[tag]
    elif re.fullmatch(r"0|-?[1-9][0-9]*", tag):
        n = int(tag)
        # Encode large decimal reads exactly without making a kernel
        # evaluate 2^64. Only the observed number determines this form.
        value = f"reflected({2**64 - n - 1})" if 2**63 <= n < 2**64 else tag
        answer = f"Answer({value})"
    else:
        raise ValueError("unknown error or noncanonical BigInt")
    return f"({answer}, [{', '.join(EVENTS[e] for e in events)}])"


def reduction(case):
    arg = hook(case.value)
    trace = "[]" if case.value[0] == "direct" else "[ReadValue, RunValue]"
    tag = case.value[1] if len(case.value) == 2 else None
    negatives = {"-1n": 0, "-3n": 2, "str:-5": 4}
    if case.op == "builtin" and tag == "1":
        return f"rw(builtin_one(base, p, {arg}, {trace}, Refl()))"
    elif case.op in ("int64", "uint64") and tag in negatives:
        args = f"{bit(case.op == 'int64')}, {arg}, {trace}, {negatives[tag]}"
        return f"rw(fixed_negative(base, p, {args}, le_of_leb(Refl()), Refl()))"
    elif case.op in ("int64", "uint64") and tag == "str: 0x10 ":
        args = f"{bit(case.op == 'int64')}, {arg}, {trace}, 16"
        return f"apply small_result(base, p, {args}, le_of_leb(Refl()), Refl())"
    elif len(case.bits) == 2 and case.bits[1] in WIDTHS:
        before = [] if case.bits[0] == "direct" else ["ReadBits", "RunBits"]
        events = ", ".join(before)
        args = f"{bit(case.op == 'signed')}, {hook(case.bits)}, {arg}, [{events}]"
        if case.bits[1] == "max" and case.value == ("return", "1n"):
            final = ", ".join(before + ["ReadValue", "RunValue"])
            return f"rw(last_one(base, p, {args}, [{final}], Refl(), Refl()))"
        return f"rw(at_width(base, p, {args}, {WIDTHS[case.bits[1]]}, Refl()))"


def certificate(case):
    # Keep the equality with the observed result separate from the
    # checked prefix. Only a failure at that Refl is a disagreement.
    lemma = reduction(case)
    if lemma:
        yield "    {"
        yield f"        {lemma};"
        yield "        Refl() }"
    else:
        yield "    { Refl() }"


ENTRIES = Probe("bigentry", "bigentry", "bigint_fractional", "BigIntProbe",
                "(base: PropertyOps<State>, p: NumericText::Policy)", certificate=certificate)
