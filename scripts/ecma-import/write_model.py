"""Read descriptor construction as an ordered sequence of conditional reads.

Keep the input property name separate from the record field being filled.
The check for mixing data and accessors comes after the final setter read.
"""
from dataclasses import dataclass
import re

from descriptor_schema import FIELDS, vocabulary
from references import Reader
from source import DEFINE_OBJECT, DEFINE_REFLECT, DEFINE_THROW, NON_ENUMERABLE, TO_DESCRIPTOR
from structured import require


ERROR = r"throw a \*(TypeError|RangeError)\* exception\."
BIT = r"\*(true|false)\*"
FLAGS = ("Configurable", "Enumerable", "Writable")
METHODS = ("Get", "Set")
NAMES = {name.lower(): name for name in FIELDS}


@dataclass(frozen=True)
class Attribute:
    name: str
    field: str
    when: str
    failure: str


@dataclass(frozen=True)
class Read:
    failure: str
    steps: tuple[Attribute, ...]
    mixed: str


@dataclass(frozen=True)
class Reject:
    test: str
    failure: str


@dataclass(frozen=True)
class Entry:
    failure: str
    operation: str


@dataclass(frozen=True)
class Hidden:
    writable: str
    enumerable: str
    configurable: str


class WriteReader(Reader):
    def __init__(self, rule):
        super().__init__(rule)
        self.after = {}
        self.field = vocabulary(self.lines)
        if rule.attributes:
            self.field.update(Get=rule.attributes.getter, Set=rule.attributes.setter)

    def guard(self, obj):
        failure, = self.match(f"If {obj} is not an Object, " + ERROR)
        self.after[self.index] = {obj: "Object"}
        return failure

    def typed(self, expression, ty, depth=0):
        name = self.bind(expression, depth)
        self.after[self.index] = {name: ty}
        return name

    def ahead(self):
        require(self.index < len(self.lines), "incomplete descriptor field")
        return self.lines[self.index]

    def attribute(self, obj, desc):
        # Look ahead only for the literal. bind checks the complete step and
        # rejects a duplicate name. Both tests use the same property key.
        key = re.search(r'\*"([a-z]+)"\*', self.ahead())
        require(key and key[1] in NAMES, "expected a descriptor property name")
        exists = self.typed(f"? HasProperty({obj}, {key[0]})", "Boolean")
        when, = self.match(f"If {exists} is " + BIT + ", then", 0)
        get = f"? Get({obj}, {key[0]})"
        flag = "ToBoolean(" in self.ahead()
        value = self.typed(f"ToBoolean({get})" if flag else get, "Boolean" if flag else "Value", 1)
        error = ""
        if self.ahead().lstrip().startswith("1. If "):
            error, = self.match(re.escape(f"If IsCallable({value}) is *false* and {value} is not *undefined*, ")
                                + ERROR, 1)
        raw, = self.match(rf"Set {desc}\.\[\[(\w+)\]\] to {value}\.", 1)
        field = next((k for k, v in self.field.items() if v == raw), None)
        require(field and flag == (field in FLAGS) and bool(error) == (field in METHODS),
                f"wrong conversion or callable check for {raw}")
        return Attribute(key[1], field, when, error)

    def read(self):
        obj = self.names["_Obj_"]
        failure = self.guard(obj)
        desc = self.typed("a new Property Descriptor that initially has no fields", "Descriptor")
        steps = tuple(self.attribute(obj, desc) for _ in FIELDS)
        require({s.field for s in steps} == set(FIELDS), "expected all six descriptor fields exactly once")
        get, put = self.field["Get"], self.field["Set"]
        self.expect(f"If {desc} has a [[{get}]] field or {desc} has a [[{put}]] field, then")
        conflict = f"If {desc} has a [[Value]] field or {desc} has a [[Writable]] field, "
        mixed, = self.match(re.escape(conflict) + ERROR, 1)
        self.expect(f"Return {desc}.")
        return Read(failure, steps, mixed)

    def throwing(self):
        obj, key, desc = (self.names[x] for x in ("_O_", "_P_", "_desc_"))
        result = self.method(obj, "[[DefineOwnProperty]]", (key, desc), 0, bind=True)
        self.after[self.index] = {result: "Boolean"}
        flag, error = self.match(f"If {result} is " + BIT + ", " + ERROR)
        self.expect("Return ~unused~.")
        return Reject(flag, error)

    def hidden(self):
        obj, key, value = (self.names[x] for x in ("_O_", "_P_", "_V_"))
        self.expect(f"Assert: {obj} is an ordinary, extensible object with no non-configurable properties.")
        flags = re.findall(BIT, self.ahead())
        require(len(flags) == 3, "expected three explicit data property attributes")
        w, e, c = flags
        desc = self.typed(f"the PropertyDescriptor {{ [[Value]]: {value}, [[Writable]]: *{w}*, "
                          f"[[Enumerable]]: *{e}*, [[Configurable]]: *{c}* }}", "Descriptor")
        self.expect(f"Perform ! DefinePropertyOrThrow({obj}, {key}, {desc}).")
        self.expect("Return ~unused~.")
        return Hidden(w, e, c)

    def entry(self, reflect):
        args = ("_target_", "_propertyKey_", "_attributes_") if reflect else ("_O_", "_P_", "_Attributes_")
        obj, raw, attributes = (self.names[x] for x in args)
        failure = self.guard(obj)
        key = self.typed(f"? ToPropertyKey({raw})", "Key")
        desc = self.typed(f"? ToPropertyDescriptor({attributes})", "Descriptor")
        if reflect:
            self.method(obj, "[[DefineOwnProperty]]", (key, desc), 0)
            return Entry(failure, "[[DefineOwnProperty]]")
        self.expect(f"Perform ? DefinePropertyOrThrow({obj}, {key}, {desc}).")
        self.expect(f"Return {obj}.")
        return Entry(failure, "DefinePropertyOrThrow")


def read(rule):
    reader = WriteReader(rule)
    if rule.clause == TO_DESCRIPTOR:
        reader.plan = reader.read()
    elif rule.clause == DEFINE_THROW:
        reader.plan = reader.throwing()
    elif rule.clause == NON_ENUMERABLE:
        reader.plan = reader.hidden()
    else:
        require(rule.clause in (DEFINE_OBJECT, DEFINE_REFLECT), "unknown definition caller")
        reader.plan = reader.entry(rule.clause == DEFINE_REFLECT)
    reader.finish()
    return reader
