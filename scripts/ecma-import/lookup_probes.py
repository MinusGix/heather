"""Returned descriptors and the effect of passing them to another definition."""
from dataclasses import dataclass
from itertools import product

from probe_results import Probe, bit, compare


FIELDS = {"enumerable": "EnumerableKey", "configurable": "ConfigurableKey", "get": "GetterKey",
          "set": "SetterKey", "value": "ValueKey", "writable": "WritableKey"}
ATOMS = {"undefined": "Undefined", "null": "Null", "symbol": "Symbol(1)", "getter": "Object(4)", "setter": "Object(5)"}
METHODS = {"undefined": "None", "getter": "Some(4)", "setter": "Some(5)"}


def value(raw):
    if type(raw) is bool:
        return f"Boolean({bit(raw)})"
    if not isinstance(raw, str) or raw not in ATOMS:
        raise ValueError("unrecognized value or identity")
    return ATOMS[raw]


def method(raw):
    if not isinstance(raw, str) or raw not in METHODS:
        raise ValueError("expected a function or explicit undefined")
    return METHODS[raw]


def property_arguments(row):
    if not isinstance(row, list) or len(row) != 5:
        raise ValueError("expected a complete ordinary property")
    kind, x, y, e, c = row
    if kind == "data":
        return "DataProperty", f"{value(x)}, {bit(y)}, {bit(e)}, {bit(c)}"
    if kind == "accessor":
        return "AccessorProperty", f"{method(x)}, {method(y)}, {bit(e)}, {bit(c)}"
    raise ValueError("unknown property kind")


def property_term(row):
    ctor, args = property_arguments(row)
    return f"{ctor}({args})"


def snapshot(fields):
    if not isinstance(fields, list):
        raise ValueError("expected a list of own properties")
    present = {}
    for field in fields:
        if not isinstance(field, list) or len(field) != 2 or not isinstance(field[0], str):
            raise ValueError("malformed descriptor property")
        k, slot = field
        if k not in FIELDS or k in present:
            raise ValueError("unexpected or duplicate key")
        present[k] = f"({FIELDS[k]}, Some({property_term(slot)}))"
    return "[" + ", ".join(present.values()) + "]"


@dataclass(frozen=True)
class Case:
    reflect: bool
    inherited: bool
    accessor: bool
    first: bool
    second: bool
    enumerable: bool
    configurable: bool

    def input(self):
        return [self.reflect, self.inherited, self.accessor, self.first, self.second, self.enumerable, self.configurable]

    def record(self):
        if self.accessor:
            head = ["accessor", "getter" if self.first else "undefined", "setter" if self.second else "undefined"]
        else:
            head = ["data", "symbol" if self.first else "undefined", self.second]
        return [*head, self.enumerable, self.configurable]

    def arguments(self):
        return f"base, {property_term(self.record())}, {bit(self.inherited)}, {bit(self.reflect)}"

    def term(self):
        return f"run({self.arguments()})"

    def decode(self, row):
        if not isinstance(row, list) or len(row) != 6:
            raise ValueError("expected freshness, fields, result, destination and two getter checks")
        fresh, fields, outcome, slot, calls, invoked = row
        if fresh is not True or type(invoked) is not int or invoked != 0:
            raise ValueError("expected an extensible descriptor and no invocations of the source methods")
        if not isinstance(calls, list) or len(calls) != int(self.inherited):
            raise ValueError("wrong number of inherited getter calls")
        for call in calls:
            if (not isinstance(call, list) or len(call) != 2 or call[0] is not True
                    or type(call[1]) is not int or call[1] != 0):
                raise ValueError("unexpected getter receiver or arguments")
        result = "None" if outcome == "TypeError" else f"Some({bit(outcome)})"
        dest = "None" if slot is None else f"Some({property_term(slot)})"
        return f"(Ok(Object(7)), {snapshot(fields)}, ({result}, {dest}))"


def cases():
    return [Case(*args) for args in product((False, True), repeat=7)]


def predict(case):
    record = case.record()
    kind, a, b, e, c = record
    fields = [("value", a), ("writable", b)] if kind == "data" else [("get", a), ("set", b)]
    fields.extend((("enumerable", e), ("configurable", c)))
    expected = [[key, ["data", x, True, True, True]] for key, x in fields]
    result, slot, calls = True, record, []
    if case.inherited:
        calls.append([True, 0])
        if case.accessor:
            slot = ["data", "null", False, e, c]
        else:
            result, slot = "TypeError", None
    return case.decode([True, expected, result, slot, calls, 0])


def proof(case):
    record = case.record()
    reflect = bit(case.reflect)
    if case.inherited:
        name = "switched" if case.accessor else "rejected"
        _, inner = property_arguments(record)
        use = f"{name}(base, {inner}, {reflect})"
    else:
        use = f"isolated(base, {property_term(record)}, {reflect}, ⟨"
        # An explicit undefined is legal without an internal [[Call]].
        g = "Refl()" if case.accessor and case.first else "()"
        p = "Refl()" if case.accessor and case.second else "()"
        use += f"{g}, {p}⟩)"
    return [f"    {{ report({case.arguments()}, _, {use}) }}"]


PROBE = Probe("lookup_checked", "publiclookup", "lookup_observation", "LookupProbe", "(base: Base)",
              certificate=proof, difference=lambda *_: "λ eq => by ground(eq)")


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all 128 descriptor copies and at least one engine")
    rows = {name: [case.decode(row) for case, row in zip(inputs, samples, strict=True)]
            for name, samples in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=predict)
