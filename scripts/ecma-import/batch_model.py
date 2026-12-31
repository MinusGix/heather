"""Read the property loops in ObjectDefineProperties and Object.getOwnPropertyDescriptors.

A step can append once to a private list. No user-observable operation
may read that list before the second loop. Track local binders by position
including the draft's reassignment of the parameter after ToObject.
"""
from dataclasses import dataclass
import re

from source import COLLECT_DESCRIPTORS, DEFINE_PROPERTIES, GET_DESCRIPTORS, OBJECT_CREATE, PARAMETER
from structured import require
from write_model import BIT, ERROR, WriteReader


@dataclass(frozen=True)
class Selection:
    enumerable: str


@dataclass(frozen=True)
class Caller:
    failure: str


@dataclass(frozen=True)
class Copy:
    skip_absent: bool


class KeyReader(WriteReader):
    def each(self, source, ty, *, reverse=False):
        order = ", in reverse List order" if reverse else ""
        name, = self.match(rf"For each element ({PARAMETER.pattern}) of {re.escape(source)}{order}, do")
        require(name not in self.bound, f"shadowed loop variable {name}")
        self.bound.add(name)
        self.after[self.index] = {name: ty}
        return name

    def own_keys(self, source):
        keys = self.method(source, "[[OwnPropertyKeys]]", (), 0, bind=True)
        self.after[self.index] = {keys: "List<Key>"}
        return keys


class Reader(KeyReader):
    def current(self, source, key):
        desc = self.method(source, "[[GetOwnProperty]]", (key,), 1, bind=True)
        self.after[self.index] = {desc: "Descriptor|Undefined"}
        return desc

    def descriptors(self, source):
        obj = self.typed(f"? ToObject({source})", "Object")
        keys = self.own_keys(obj)
        target = self.typed("OrdinaryObjectCreate(%Object.prototype%)", "Object")
        key = self.each(keys, "Key")
        desc = self.current(obj, key)
        materialized = self.typed(f"FromPropertyDescriptor({desc})", "Object|Undefined", 1)
        negative, = self.match(re.escape(f"If {materialized} is ") + "(not )?" + re.escape(
            f"*undefined*, perform ! CreateDataPropertyOrThrow({target}, {key}, {materialized})."), 1)
        self.expect(f"Return {target}.")
        return Copy(skip_absent=bool(negative))

    def properties(self, target, source):
        if self.ahead().startswith("1. Set "):
            self.expect(f"Set {source} to ? ToObject({source}).")
            props = source
            self.after[self.index] = {source: "Object"}
        else:
            props = self.typed(f"? ToObject({source})", "Object")
        keys = self.own_keys(props)
        pending = self.typed("a new empty List", "List<PropertyUpdate>")
        key = self.each(keys, "Key")
        current = self.current(props, key)
        guard = f"If {current} is not *undefined* and {current}.[[Enumerable]] is "
        enumerable, = self.match(re.escape(guard) + BIT + ", then", 1)
        obj = self.typed(f"? Get({props}, {key})", "Value", 2)
        desc = self.typed(f"? ToPropertyDescriptor({obj})", "Descriptor", 2)
        self.expect(f"Append the Record {{ [[Key]]: {key}, [[Descriptor]]: {desc} }} to {pending}.", 2)
        pair = self.each(pending, "PropertyUpdate")
        self.expect(f"Perform ? DefinePropertyOrThrow({target}, {pair}.[[Key]], {pair}.[[Descriptor]]).", 1)
        self.expect(f"Return {target}.")
        return Selection(enumerable)

    def define(self, target, source):
        reject = self.guard(target)
        self.expect(f"Return ? ObjectDefineProperties({target}, {source}).")
        return Caller(reject)

    def create(self, proto, source):
        guard = f"If {proto} is not an Object and {proto} is not *null*, "
        reject, = self.match(re.escape(guard) + ERROR)
        self.after[self.index] = {proto: "Object|Null"}
        obj = self.typed(f"OrdinaryObjectCreate({proto})", "Object")
        self.expect(f"If {source} is not *undefined*, then")
        self.expect(f"Return ? ObjectDefineProperties({obj}, {source}).", 1)
        self.expect(f"Return {obj}.")
        return Caller(reject)


def read(rule):
    r = Reader(rule)
    if rule.clause == GET_DESCRIPTORS:
        r.plan = r.descriptors(r.names["_O_"])
    else:
        handlers = {COLLECT_DESCRIPTORS: r.properties, DEFINE_PROPERTIES: r.define, OBJECT_CREATE: r.create}
        require(rule.clause in handlers, "unknown batch operation")
        r.plan = handlers[rule.clause](r.names["_O_"], r.names["_Properties_"])
    r.finish()
    return r
