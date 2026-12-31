"""Check both public definitions, their observable read order and the installed property."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare


KEYS = ("enumerable", "configurable", "value", "writable", "get", "set")
NAMES = ("EnumerableKey", "ConfigurableKey", "ValueKey", "WritableKey", "GetterKey", "SetterKey")
VALUES = {"undef": "Undefined", "null": "Null", "yes": "Boolean(true)", "no": "Boolean(false)",
          "object": "Object(4)", "getter": "Object(5)", "setter": "Object(6)", "symbol": "Symbol(8)"}
METHODS = {"undef": "None", "getter": "Some(5)", "setter": "Some(6)"}
EXCEPTIONS = {"hasError": "Null", "getError": "Boolean(false)", "type": "Object(7)"}
THROWS = {name: f"Err({value})" for name, value in EXCEPTIONS.items()}
RESULTS = {"target": "Ok(Object(1))", "yes": "Ok(Boolean(true))", "no": "Ok(Boolean(false))", **THROWS}
BASE = ("object", "null", "yes", "symbol", "undef", "setter")


def sequence(entries):
    return "[" + ", ".join(entries) + "]"


def responses(fields):
    def response(tag):
        if tag in VALUES:
            return f"Supply({VALUES[tag]})"
        return {"skip": "SkipField", "hasError": "ThrowOnHas", "getError": "ThrowOnGet"}[tag]
    return sequence(map(response, fields))


@dataclass(frozen=True)
class Case:
    reflect: bool
    opened: bool
    fields: tuple[str, ...]

    def input(self):
        return [self.reflect, self.opened, self.fields]

    def args(self):
        return f"base, {bit(self.reflect)}, {bit(self.opened)}, {responses(self.fields)}"

    def term(self):
        return f"trial({self.args()})"

    def proposal(self, row):
        result, slot, events = row
        return f"({RESULTS[result]}, {slot}, {errors(result)}, {sequence(reversed(events))})"


def mixed(fields):
    return any(k != "skip" for k in fields[2:4]) and any(k != "skip" for k in fields[4:])


def cases():
    inputs = []
    for mask in product((False, True), repeat=6):
        fields = tuple(v if test else "skip" for v, test in zip(BASE, mask, strict=True))
        inputs.append((True, fields))
        if not mixed(fields):
            inputs.append((False, fields))
    for i, problem in product(range(6), ("hasError", "getError")):
        inputs.append((True, BASE[:i] + (problem,) + BASE[i + 1:]))
    for bad in ("object", "null", "no"):
        # A bad getter suppresses a throwing setter. A bad setter is the
        # last read, here on an otherwise valid accessor descriptor.
        inputs.extend(((True, BASE[:4] + (bad, "getError")), (True, ("skip",) * 5 + (bad,))))
    inputs.extend(((True, ("no", "yes", "undef", "no", "skip", "skip")),
                   (True, ("no", "yes", "skip", "skip", "getter", "undef"))))
    return [Case(reflect, opened, fields) for opened, fields in inputs for reflect in (False, True)]


def event(kind, key):
    if key not in KEYS:
        raise ValueError("unknown field in descriptor log")
    k = f"DescriptorKey::key({NAMES[KEYS.index(key)]})"
    return f"Tested({k})" if kind == "has" else f"Fetched({k}, Object(2))"


def observed(entry):
    if not isinstance(entry, list):
        raise ValueError("expected an attribute observation")
    if len(entry) == 2 and entry[0] == "has":
        return event(*entry)
    if len(entry) == 3 and entry[0] == "get" and entry[2] is True:
        return event(entry[0], entry[1])
    raise ValueError("unexpected operation or Get receiver")


def property_slot(row):
    if row is None:
        return "None"
    if not isinstance(row, list) or len(row) != 5 or not all(isinstance(x, str) for x in row[:2]):
        raise ValueError("expected an own property")
    kind, x, y, visible, change = row
    if kind == "data" and x in VALUES:
        parts = f"DataProperty({VALUES[x]}, {bit(y)}"
    elif kind == "accessor" and x in METHODS and isinstance(y, str) and y in METHODS:
        parts = f"AccessorProperty({METHODS[x]}, {METHODS[y]}"
    else:
        raise ValueError("unrecognized property")
    return f"Some({parts}, {bit(visible)}, {bit(change)}))"


def errors(result):
    return "[TypeError]" if result == "type" else "[]"


def answer(row):
    if not isinstance(row, list) or len(row) != 3:
        raise ValueError("expected a definition result, own property and access log")
    result, slot, log = row
    if not isinstance(result, str) or result not in RESULTS or not isinstance(log, list):
        raise ValueError("unrecognized result or access log")
    return result, property_slot(slot), tuple(map(observed, log))


def truth(tag):
    return tag not in ("skip", "no", "null", "undef")


def value(tag, index):
    if tag == "skip":
        return "None"
    if index < 4:
        actual = VALUES[tag] if index == 2 else bit(truth(tag))
    else:
        actual = METHODS[tag]
    return f"Some({actual})"


def failure(i, tag):
    if tag in THROWS:
        return tag
    if i >= 4 and tag not in METHODS and tag != "skip":
        return "type"
    return None


def reads(case):
    for i, (k, tag) in enumerate(zip(KEYS, case.fields, strict=True)):
        events = [event("has", k)]
        if tag not in ("skip", "hasError"):
            events.append(event("get", k))
        error = failure(i, tag)
        yield i, events, error
        if error:
            break


def predict(case):
    events = []
    for _, log, error in reads(case):
        events.extend(log)
        if error:
            return case.proposal((error, "None", events))
    if mixed(case.fields):
        return case.proposal(("type", "None", events))
    if not case.opened:
        return case.proposal(("no" if case.reflect else "type", "None", events))
    e, c, v, w, g, p = case.fields
    if g != "skip" or p != "skip":
        slot = ["accessor", "undef" if g == "skip" else g, "undef" if p == "skip" else p]
    else:
        slot = ["data", "undef" if v == "skip" else v, truth(w)]
    result = "yes" if case.reflect else "target"
    return case.proposal((result, property_slot(slot + [truth(e), truth(c)]), events))


def certificate(case):
    # Only propose intermediate states. A Refl checks each individual
    # HasProperty/Get action and another checks the final observed heap.
    lines, path, fields = ["    {"], [], []
    for i, events, problem in reads(case):
        name = f"log{i + 1}"
        items = list(reversed(events)) + ([f"..log{i}"] if i else [])
        lines.append(f"        let {name} := {sequence(items)};")
        rest = responses(case.fields[i + 1:])
        state = f"at({bit(case.opened)}, {rest}, {name}, {errors(problem)})"
        if problem:
            result = THROWS[problem]
            path.append(f"Inr(⟨{EXCEPTIONS[problem]}, {state}, Refl(), Refl()⟩)")
            closing = len(path) - 1
            break
        actual = value(case.fields[i], i)
        fields.append(actual)
        path.append(f"Inl(⟨{actual}, {state}, Refl(),")
    else:
        e, c, v, w, g, p = fields
        result = f"Ok(DescriptorInput::mk({v}, {w}, {g}, {p}, {e}, {c}))"
        closing = len(path)
        path.append("Refl()")
    path[-1] += "⟩)" * closing + ", Refl())"
    lines.append(f"        via_trace({case.args()}, {result}, {state},")
    lines.extend("            " + step for step in path)
    return lines + ["    }"]


def difference(case, actual):
    # A proof by projection avoids comparing two long logs of values.
    if actual.endswith(event("has", "configurable") + "])"):
        return "first_difference(Refl(), Refl())"
    return "λ eq => by ground(eq)"


PROBE = Probe("public_define_checked", "publicdefine", "public_difference", "PublicProbe", "(base: Base)",
              certificate=certificate, difference=difference)


def check(inputs, samples, replay):
    if not samples or inputs != cases():
        raise ValueError("expected the complete public definition matrix and at least one engine")
    proposals = {engine: [c.proposal(row) for c, row in zip(inputs, rows, strict=True)]
                 for engine, rows in samples.items()}
    return compare(PROBE, inputs, proposals, replay, predict=predict)


@dataclass(frozen=True)
class Pair:
    reflect: bool
    inherited: bool
    install: bool

    def input(self):
        return [self.reflect, self.inherited, self.install]

    def term(self):
        return f"run(base, {bit(self.reflect)}, {bit(self.inherited)}, {bit(self.install)})"


def pairs():
    return [Pair(*args) for args in product((False, True), repeat=3)]


def visit(call):
    if not isinstance(call, list) or len(call) != 3:
        raise ValueError("expected a getter id, receiver check and argument count")
    name, receiver, count = call
    if name not in ("e", "c") or receiver is not True or type(count) is not int or count != 0:
        raise ValueError("unexpected getter or invocation")
    return f"Visit::mk({5 if name == 'e' else 6}, Object(2), [])"


def pair_result(row):
    if not isinstance(row, list) or len(row) != 4:
        raise ValueError("expected an outcome, calls, target slot and getter check")
    result, calls, slot, present = row
    if result not in ("e", "c", "target", "yes") or not isinstance(calls, list) or present is not True:
        raise ValueError("missing second getter or unknown result")
    outcome = f"Err(tag({bit(result == 'e')}))" if result in ("e", "c") else RESULTS[result]
    log = sequence(map(visit, reversed(calls)))
    return f"({outcome}, {log}, {property_slot(slot)}, Some(accessor(6)))"


def predict_pair(case):
    log = [["e", True, 0]]
    if case.install:
        log.append(["c", True, 0])
    return pair_result(["c" if case.install else "e", log, None, True])


def pair_proof(case):
    law = "changed" if case.install else "order"
    return [f"    {{ {law}(base, _, _) }}"]


def pair_difference(case, actual):
    if actual.split(", ", 1)[0] != predict_pair(case).split(", ", 1)[0]:
        return "apply distinct; by decide"
    return "λ eq => by ground(eq)"


PAIR = Probe("descriptor_pair_checked", "descriptorpair", "descriptor_observation", "DescriptorPair", "(base: Base)",
             certificate=pair_proof, difference=pair_difference)
