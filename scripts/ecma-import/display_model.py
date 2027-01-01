"""Read FromPropertyDescriptor, single-property lookups and own property predicates.

A field test, the key of the new property and the original field must
agree. Preserve construction order even though readback cares only about
presence. Require the freshness assertion before any ! call.
"""
from dataclasses import dataclass

from descriptor_schema import FIELDS
from source import FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT
from source import HAS_OWN, OBJECT_HAS_OWN, PROTO_HAS_OWN, IS_ENUMERABLE, OWN_TESTS
from structured import require
from write_model import WriteReader


@dataclass(frozen=True)
class Display:
    fields: tuple[str, ...]


@dataclass(frozen=True)
class Lookup:
    reject: str  # empty when ToObject handles conversion


@dataclass(frozen=True)
class OwnTest:
    conversions: tuple[str, ...]
    result: str  # invoke HasOwnProperty, check presence, or read Enumerable


class Reader(WriteReader):
    def display(self):
        desc = self.names["_Desc_"]
        self.expect(f"If {desc} is *undefined*, return *undefined*.")
        self.after[self.index] = {desc: "Descriptor"}
        obj = self.typed("OrdinaryObjectCreate(%Object.prototype%)", "Object")
        self.expect(f"Assert: {obj} is an extensible ordinary object with no own properties.")
        fields = []
        for _ in FIELDS:
            article, raw = self.match(rf"If {desc} has (an?) \[\[(\w+)\]\] field, then")
            slot = next((k for k, v in self.field.items() if v == raw), None)
            require(slot in FIELDS and slot not in fields, f"unexpected or repeated field {raw}")
            require(article == ("an" if slot == "Enumerable" else "a"), "unrecognized presence test")
            destination = f'*"{slot.lower()}"*'
            self.expect(f"Perform ! CreateDataPropertyOrThrow({obj}, {destination}, {desc}.[[{raw}]]).", 1)
            fields.append(slot)
        self.expect(f"Return {obj}.")
        return Display(tuple(fields))

    def own_test(self, clause):
        # Two calls on arbitrary Values. Record their actual order so
        # that interchanging them changes both the term and its proof.
        conversions = []
        if clause == HAS_OWN:
            obj, key = self.names["_O_"], self.names["_P_"]
        else:
            anchor = {PROTO_HAS_OWN: "hasownproperty", IS_ENUMERABLE: "propertyisenumerable"}.get(clause)
            target = "*this* value" if anchor else self.names["_O_"]
            value = self.names["_V_" if anchor else "_P_"]
            inputs = {"ToObject": (target, "Object"), "ToPropertyKey": (value, "Key")}
            bound = {}
            for _ in range(2):
                callee = "ToObject" if "ToObject(" in self.ahead() else "ToPropertyKey"
                require(callee not in bound, "repeated coercion in own property test")
                argument, ty = inputs[callee]
                step = f"step-{anchor}-{callee.lower()}" if anchor else None
                name = self.bind(f"? {callee}({argument})", anchor=step)
                self.after[self.index] = {name: ty}
                bound[callee] = name
                conversions.append(callee)
            obj, key = bound["ToObject"], bound["ToPropertyKey"]
        if clause in (OBJECT_HAS_OWN, PROTO_HAS_OWN):
            self.expect(f"Return ? HasOwnProperty({obj}, {key}).")
            return OwnTest(tuple(conversions), "invoke")
        desc = self.method(obj, "[[GetOwnProperty]]", (key,), 0, bind=True)
        self.after[self.index] = {desc: "Descriptor|Undefined"}
        self.expect(f"If {desc} is *undefined*, return *false*.")
        result = "*true*" if clause == HAS_OWN else f"{desc}.[[Enumerable]]"
        self.expect(f"Return {result}.")
        return OwnTest(tuple(conversions), "present" if clause == HAS_OWN else "enumerable")

    def lookup(self, reflect):
        if reflect:
            obj = self.names["_target_"]
            reject = self.guard(obj)
            raw = self.names["_propertyKey_"]
        else:
            obj = self.typed(f"? ToObject({self.names['_O_']})", "Object")
            reject = ""
            raw = self.names["_P_"]
        key = self.typed(f"? ToPropertyKey({raw})", "Key")
        desc = self.method(obj, "[[GetOwnProperty]]", (key,), 0, bind=True)
        self.after[self.index] = {desc: "Descriptor|Undefined"}
        self.expect(f"Return FromPropertyDescriptor({desc}).")
        return Lookup(reject)


def read(rule):
    reader = Reader(rule)
    if rule.clause == FROM_DESCRIPTOR:
        reader.plan = reader.display()
    elif rule.clause in OWN_TESTS:
        reader.plan = reader.own_test(rule.clause)
    else:
        require(rule.clause in (LOOKUP_REFLECT, LOOKUP_OBJECT), "unknown descriptor caller")
        reader.plan = reader.lookup(rule.clause == LOOKUP_REFLECT)
    reader.finish()
    return reader
