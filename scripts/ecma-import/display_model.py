"""Read FromPropertyDescriptor and both single-property lookups.

A field test, the key of the new property and the original field must
agree. Preserve construction order even though readback cares only about
presence. Require the freshness assertion before any ! call.
"""
from dataclasses import dataclass

from descriptor_schema import FIELDS
from source import FROM_DESCRIPTOR, LOOKUP_OBJECT, LOOKUP_REFLECT
from structured import require
from write_model import WriteReader


@dataclass(frozen=True)
class Display:
    fields: tuple[str, ...]


@dataclass(frozen=True)
class Lookup:
    reject: str  # empty when ToObject handles conversion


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
    else:
        require(rule.clause in (LOOKUP_REFLECT, LOOKUP_OBJECT), "unknown descriptor caller")
        reader.plan = reader.lookup(rule.clause == LOOKUP_REFLECT)
    reader.finish()
    return reader
