"""Read array length changes, indexed definitions and allocation.

The numeric conversion of the proposed length occurs twice. The lookup
of the old length is a *later* step. An unsuccessful deletion is an exit
from the loop, not an instruction to continue deleting lower entries.
"""
from dataclasses import dataclass
import re

from source import ARRAY_CREATE, ARRAY_DEFINE, ARRAY_SET_LENGTH, PARAMETER
from structured import require
from write_model import BIT, ERROR, WriteReader


KEY = '*"length"*'
ONE = "*1*<sub>𝔽</sub>"
TAG = "(" + PARAMETER.pattern + ")"


@dataclass(frozen=True)
class Resize:
    mismatch: str
    error: str
    descending: bool
    failed: str


@dataclass(frozen=True)
class Indexed:
    locked: str
    rejected: str
    success: str


@dataclass(frozen=True)
class Create:
    bits: int
    error: str
    writable: str
    enumerable: str
    configurable: str


def write(obj, desc, key=KEY):
    return f"! OrdinaryDefineOwnProperty({obj}, {key}, {desc})"


def value(name):
    return f"{name}.[[Value]]"


def writable(name):
    return f"{name}.[[Writable]]"


class Reader(WriteReader):
    def __init__(self, rule, earlier):
        super().__init__(rule)
        require(rule.indices is not None, "missing array index definition")
        self.before = {}
        self.earlier = earlier
        self.bits = rule.indices.array_bits

    def literal(self, prefix, depth=0):
        result, = self.match(re.escape(prefix) + BIT + r"\.", depth)
        return result

    def old(self, obj, depth=0):
        desc = self.typed(f"OrdinaryGetOwnProperty({obj}, {KEY})", "Descriptor|Undefined", depth)
        # ES2025's classification took an optional descriptor. In 2026
        # both consumers must first discharge the undefined case.
        if not self.earlier:
            self.expect(f"Assert: {desc} is not *undefined*.", depth)
            self.after[self.index] = {desc: "Descriptor"}
        self.expect(f"Assert: IsDataDescriptor({desc}) is *true*.", depth)
        self.after[self.index] = {desc: "Descriptor"}
        self.expect(f"Assert: {desc}.[[Configurable]] is *false*.", depth)
        return desc, self.typed(value(desc), "Number", depth)

    def resize(self, obj, desc):
        self.expect(f"If {desc} does not have a [[Value]] field, then")
        self.expect(f"Return {write(obj, desc)}.", 1)
        change = self.typed(f"a copy of {desc}", "Descriptor")
        arg = value(desc)
        size = self.bind(f"? ToUint32({arg})", anchor="step-arraysetlength-newlen")
        self.after[self.index] = {size: "Number"}
        check = self.bind(f"? ToNumber({arg})", anchor="step-arraysetlength-numberlen")
        self.after[self.index] = {check: "Number"}
        mismatch, error = self.match(re.escape(f"If SameValueZero({size}, {check}) is ") + BIT + ", " + ERROR)
        self.expect(f"Set {value(change)} to {size}.")
        current, old = self.old(obj)
        self.expect(f"If {size} ≥ {old}, then")
        self.expect(f"Return {write(obj, change)}.", 1)
        self.expect(f"If {writable(current)} is *false*, return *false*.")
        self.expect(f"If {change} does not have a [[Writable]] field or {writable(change)} is *true*, then")
        keep = self.typed("*true*", "Boolean", 1)
        self.expect("Else,")
        self.expect("NOTE: Setting the [[Writable]] attribute to *false* is deferred in case any elements "
                    "cannot be deleted.", 1)
        self.expect(f"Let {keep} be *false*.", 1)
        self.expect(f"Set {writable(change)} to *true*.", 1)
        ok = self.typed(write(obj, change), "Boolean")
        self.expect(f"If {ok} is *false*, return *false*.")
        key, order = self.match(rf"For each own property key {TAG} of {obj} such that \1 is an array index "
                                rf"and ! ToUint32\(\1\) ≥ {size}, in (ascending|descending) numeric index order, do")
        require(key not in self.bound, f"shadowed key {key}")
        self.bound.add(key)
        # The binder is in scope in the selection predicate as well.
        self.before[self.index] = {key: "String"}
        deleted = self.typed(f"! {obj}.[[Delete]]({key})", "Boolean", 1)
        self.expect(f"If {deleted} is *false*, then", 1)
        self.expect(f"Set {value(change)} to ! ToUint32({key}) + {ONE}.", 2)
        self.expect(f"If {keep} is *false*, set {writable(change)} to *false*.", 2)
        self.expect(f"Perform {write(obj, change)}.", 2)
        failed = self.literal("Return ", 2)
        self.expect(f"If {keep} is *false*, then")
        lock = "PropertyDescriptor { [[Writable]]: *false* }"
        self.expect(f"Set {ok} to {write(obj, lock)}.", 1)
        self.expect(f"Assert: {ok} is *true*.", 1)
        self.expect("Return *true*.")
        return Resize(mismatch, error, order == "descending", failed)

    def indexed(self, obj, key, desc):
        resize = f"? ArraySetLength({obj}, {desc})."
        if self.earlier:
            self.expect(f"If {key} is {KEY}, then")
            self.expect(f"Return {resize}", 1)
            self.expect(f"Else if {key} is an array index, then")
        else:
            self.expect(f"If {key} is {KEY}, return {resize}")
            self.expect(f"If {key} is an array index, then")
        self.after[self.index] = {key: "String"}
        current, old = self.old(obj, 1)
        self.expect(f"Assert: {old} is a non-negative integral Number.", 1)
        index = self.typed(f"! ToUint32({key})", "Number", 1)
        locked = self.literal(f"If {index} ≥ {old} and {writable(current)} is *false*, return ", 1)
        ok = self.typed(write(obj, desc, key), "Boolean", 1)
        rejected = self.literal(f"If {ok} is *false*, return ", 1)
        self.expect(f"If {index} ≥ {old}, then", 1)
        self.expect(f"Set {value(current)} to {index} + {ONE}.", 2)
        self.expect(f"Set {ok} to {write(obj, current)}.", 2)
        self.expect(f"Assert: {ok} is *true*.", 2)
        success = self.literal("Return ", 1)
        self.after[self.index] = {key: "Key"}
        self.expect(f"Return ? OrdinaryDefineOwnProperty({obj}, {key}, {desc}).")
        return Indexed(locked, rejected, success)

    def create(self, size, parent):
        error, = self.match(re.escape(f"If {size} > 2<sup>{self.bits}</sup> - 1, ") + ERROR)
        self.expect(f"If {parent} is not present, set {parent} to %Array.prototype%.")
        obj = self.typed("MakeBasicObject(« [[Prototype]], [[Extensible]] »)", "Object")
        self.expect(f"Set {obj}.[[Prototype]] to {parent}.")
        self.expect(f'Set {obj}.[[DefineOwnProperty]] as specified in <emu-xref href="#{ARRAY_DEFINE}"></emu-xref>.')
        self.after[self.index] = {obj: "Array"}
        prefix = f'Perform ! OrdinaryDefineOwnProperty({obj}, {KEY}, PropertyDescriptor {{ [[Value]]: 𝔽({size}), '
        flags = ", ".join(re.escape(f"[[{flag}]]: ") + BIT for flag in ("Writable", "Enumerable", "Configurable"))
        attrs = self.match(re.escape(prefix) + flags + re.escape(" })."))
        self.expect(f"Return {obj}.")
        return Create(self.bits, error, *attrs)


def read(rule, earlier=False):
    r = Reader(rule, earlier)
    if rule.clause == ARRAY_CREATE:
        r.plan = r.create(r.names["_length_"], r.names["_proto_"])
    elif rule.clause == ARRAY_SET_LENGTH:
        r.plan = r.resize(r.names["_A_"], r.names["_Desc_"])
    else:
        require(rule.clause == ARRAY_DEFINE and bool(rule.receiver), "expected the array internal method")
        r.plan = r.indexed(rule.receiver, r.names["_P_"], r.names["_Desc_"])
    r.finish()
    return r
