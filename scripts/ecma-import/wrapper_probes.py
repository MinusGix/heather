"""Constructor inputs and lossless observations from wrapper-cases.js."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit


NUMBERS = {
    "0": "JSNumber::zero(false)", "-0": "JSNumber::zero(true)", "1": "JSNumber::one",
    "NaN": "JSNumber::nan", "Infinity": "Inf(false, ())", "-Infinity": "Inf(true, ())",
}
VALUES = {
    "undefined": "Undefined", "null": "Null", "true": "Boolean(true)", "false": "Boolean(false)",
    **{x: f"Number({v})" for x, v in NUMBERS.items()},
    "0n": "BigInt(0)", "1n": "BigInt(1)", "symbol": "Symbol(1)",
}
EVENTS = {
    "get-toSource": "GetSource", "call-toSource": "InvokeSource",
    "get-primitive": "GetPrimitive", "call-primitive": "InvokePrimitive",
    "get-valueOf": "GetValue", "call-valueOf": "InvokeValue",
    "get-toString": "GetString", "call-toString": "InvokeString", "prototype": "Prototype",
}
TARGETS = {
    "call": "Plain",
    **{prefix + key: f"Read({result}, {bit(bool(prefix))})"
       for key, result in [("fallback", "Ok(Undefined)"), ("object", "Ok(Object(5))"), ("throw", "Err(Null)")]
       for prefix in ["", "revoke-"]},
}
PROTOTYPES = {"custom": 5, "Number": 6, "Boolean": 7}


def result(tag):
    if tag == "throw":
        return "Err(Null)"
    if tag == "self":
        return "Ok(Object(0))"
    return f"Ok({VALUES[tag]})"


def argument(script):
    match script:
        case ("missing",): return "Missing"
        case ("get-error",): return "FailGet"
        case ("non-callable",): return "NonCallable"
        case ("direct", "all"): return "All"
        case ("direct", tag): return f"Direct({VALUES[tag]})"
        case ("exotic" | "revoke" as action, tag):
            return f"Exotic({result(tag)}, {bit(action == 'revoke')})"
        case ("ordinary", a, b):
            return f"Ordinary({result(a)}, {result(b)})"
    raise ValueError(f"unrecognized argument {script}")


@dataclass(frozen=True)
class Case:
    kind: str
    script: tuple
    target: str

    def input(self):
        return [self.kind, self.script, self.target]

    def new_target(self):
        if self.target in ("direct", "apply"):
            return "Plain"
        if self.target == "new":
            return {"Number": "NewNumber", "Boolean": "NewBoolean"}[self.kind]
        return TARGETS[self.target]

    def term(self):
        kind = {"Number": "AsNumberBox", "Boolean": "AsBooleanBox"}[self.kind]
        return f"observe(base, policy, {kind}, {argument(self.script)}, {self.new_target()})"


def cases():
    scripts = [("missing",), *(("direct", tag) for tag in VALUES), ("get-error",), ("non-callable",)]
    scripts.extend(("exotic", tag) for tag in ("1n", "-0", "symbol", "throw", "self"))
    scripts.extend(("revoke", tag) for tag in ("1n", "throw", "symbol"))
    scripts.extend(("ordinary", a, b) for a, b in (("1n", "throw"), ("throw", "1n"),
                                                   ("self", "-0"), ("self", "throw"), ("self", "self")))
    for combination in product(("Number", "Boolean"), scripts, (*TARGETS, "new")):
        yield Case(*combination)
    for script in [("non-callable",), ("exotic", "self"), ("ordinary", "self", "self")]:
        for form in ("direct", "apply"):
            yield Case("Number", script, form)


def browser_cases():
    for target in (*TARGETS, "new"):
        yield Case("Boolean", ("direct", "all"), target)


def payload(value):
    if type(value) is bool:
        return f"Boolean({bit(value)})"
    if type(value) is str and value in NUMBERS:
        return f"Number({NUMBERS[value]})"
    raise ValueError(f"unexpected primitive {value!r}")


def observation(row):
    if type(row) is not list or len(row) < 2 or type(row[1]) is not list:
        raise ValueError("expected a completion and a trace")
    if not all(type(e) is str and e in EVENTS for e in row[1]):
        raise ValueError("unrecognized event")
    trace = "[" + ", ".join(EVENTS[e] for e in row[1]) + "]"
    match row:
        case ["type-error", _]: outcome = "TypeFailure"
        case ["threw", _]: outcome = "Thrown(Null)"
        case ["value", _, v]: outcome = f"ValueResult({payload(v)})"
        case ["box", _, str(name), flag, truth, v] if name in PROTOTYPES:
            outcome = f"Boxed({PROTOTYPES[name]}, {bit(flag)}, {bit(truth)}, {payload(v)})"
        case _: raise ValueError("unexpected constructor result")
    return f"({outcome}, {trace})"


def split(case):
    if case.kind != "Number":
        return False
    return case.script[0] not in ("direct", "missing") or case.script == ("direct", "1n")


def prefix(script):
    """Untrusted proposals for the argument conversion, checked before
    using them at any new target. A thrown null is distinct from TypeError."""
    tag = script[0]
    events = [] if tag == "direct" else ["GetPrimitive"]
    if tag in ("exotic", "revoke"):
        events.append("InvokePrimitive")
    if tag == "ordinary":
        events.extend(["GetValue", "InvokeValue"])
        if script[1] == "self":
            events.extend(["GetString", "InvokeString"])
    value = script[-1] if tag != "ordinary" or script[1] == "self" else script[1]
    state = "13", "None"
    if value in ("non-callable", "symbol", "self"):
        outcome, state = "Err(Object(13))", ("14", "Some((13, TypeError))")
    elif value in ("throw", "get-error"):
        outcome = "Err(Null)"
    else:
        outcome = "Ok(" + NUMBERS[{"1n": "1", "-0": "-0"}[value]] + ")"
    end = f"CreationHeap::start({state[0]}, State::mk([{', '.join(events)}], {bit(tag == 'revoke')}, {state[1]}))"
    return outcome, end


def lemma(script):
    return "convert_" + "_".join(script).replace("-", "minus_")


def prelude(cases):
    for script in sorted({case.script for case in cases if split(case)}):
        outcome, end = prefix(script)
        yield f"    theorem {lemma(script)}(base: PropertyOps<Heap>, policy: NumericText::Policy, target: Target):"
        yield f"        convert(base, policy, {argument(script)}, target) = ({outcome}, {end})"
        yield "    {"
        if outcome == "Ok(JSNumber::one)":
            yield "        rw(-one_conversion);"
        yield "        Refl()"
        yield "    }"


def certificate(case):
    if not split(case):
        yield "    { Refl() }"
        return
    arg = argument(case.script)
    target = case.new_target()
    outcome, end = prefix(case.script)
    yield "    {"
    yield f"        have done := {lemma(case.script)}(base, policy, {target});"
    yield f"        rw(converted(base, policy, {arg}, {target}, {outcome}, {end}, done));"
    yield "        Refl() }"


def without_source(actual):
    # Retain the observed trace. Propose a second trace only when
    # the diagnostic suffix is the only candidate for removal.
    suffix = ", GetSource, InvokeSource])"
    if actual.endswith(suffix):
        return actual.removesuffix(suffix) + "])"


def probe(name):
    return Probe(name, name, "wrapper_observations", "WrapperProbe",
                 "(base: PropertyOps<Heap>, policy: NumericText::Policy)",
                 certificate=certificate, counterproposal=without_source, prelude=prelude)


WRAPPERS = probe("wrapper")
WEB = probe("web_wrapper")
