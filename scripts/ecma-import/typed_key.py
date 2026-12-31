"""Read canonical keys and their dispatch in integer-indexed exotic objects."""
from dataclasses import dataclass
import re

from descriptor_schema import FIELDS, vocabulary
from source import ORDINARY_OWN, INDEX_OWN, INDEX_DEFINE, INDEX_DELETE, CANONICAL, INDEX_GET, INDEX_HAS, INDEX_SET
from structured import require
from view_model import ViewReader


@dataclass(frozen=True)
class Canonical:
    # Sign of the Number returned by the exception to the round-trip test.
    negative: str


@dataclass(frozen=True)
class Branch:
    indexed: str
    ordinary: str


@dataclass(frozen=True)
class Assignment(Branch):
    same: str
    success: str
    valid: str
    result: str


@dataclass(frozen=True)
class Lookup:
    # Each target field names the source attribute it copies.
    source: tuple[str, ...]


@dataclass(frozen=True)
class ElementProperty(Branch):
    writable: str
    enumerable: str
    configurable: str


@dataclass(frozen=True)
class Deletion(Branch):
    test: str
    result: str
    other: str


@dataclass(frozen=True)
class Definition(Branch):
    valid: tuple[str, str]
    limits: tuple[tuple[str, str, str], ...]
    success: str


ATTRIBUTE_KINDS = {field: group for group in (("Value",), ("Writable", "Enumerable", "Configurable"), ("Get", "Set"))
                   for field in group}

BIT = r"\*(true|false)\*"


class KeyReader(ViewReader):
    def canonical(self):
        arg = self.param("argument")
        sign, = self.match(rf'If {arg} is \*"-0"\*, return \*([-+])0\*<sub>𝔽</sub>\.')
        number = self.typed(f"! ToNumber({arg})", "Number")
        self.expect(f"If ! ToString({number}) is {arg}, return {number}.")
        self.expect("Return *undefined*.")
        return Canonical({"-": "true", "+": "false"}[sign])

    def lookup(self):
        obj, key = self.param("O"), self.param("P")
        self.expect(f"If {obj} does not have an own property with key {key}, return *undefined*.")
        desc = self.bind("a newly created Property Descriptor with no fields")
        cell = self.bind(f"{obj}'s own property whose key is {key}")

        names = vocabulary(self.lines)

        def copy(target, depth):
            left = f"Set {desc}.[[{names[target]}]] to the value of {cell}'s [["
            current, = self.match(re.escape(left) + r"([A-Za-z]+)\]\] attribute\.", depth)
            allowed = {names[k]: k for k in ATTRIBUTE_KINDS[target]}
            require(current in allowed, f"incompatible property attribute {current}")
            return allowed[current]

        self.expect(f"If {cell} is a data property, then")
        data = copy("Value", 1), copy("Writable", 1)
        self.expect("Else,")
        self.expect(f"Assert: {cell} is an accessor property.", 1)
        access = copy("Get", 1), copy("Set", 1)
        common = copy("Enumerable", 0), copy("Configurable", 0)
        require("Writable" not in common, "accessor descriptors have no Writable attribute")
        self.expect(f"Return {desc}.")
        return Lookup(data + access + common)

    def own(self, obj, key, index):
        value = self.typed(f"TypedArrayGetElement({obj}, {index})", "Value", 2)
        self.expect(f"If {value} is *undefined*, return *undefined*.", 2)
        pattern = re.escape("Return the PropertyDescriptor { [[Value]]: " + value)
        for field in ("Writable", "Enumerable", "Configurable"):
            pattern += re.escape(f", [[{field}]]: ") + BIT
        flags = self.match(pattern + re.escape(" }."), 2)
        self.expect(f"Return OrdinaryGetOwnProperty({obj}, {key}).")
        return ElementProperty("get_element", "get_own", *flags)

    def deletion(self, obj, key, valid):
        pattern = re.escape(f"If {valid} is ") + rf"{BIT}, return {BIT}"
        if self.earlier:
            test, yes, no = self.match(pattern + rf"; else return {BIT}\.", 2)
        else:
            test, yes = self.match(pattern + r"\.", 2)
            no, = self.match(rf"Return {BIT}\.", 2)
        self.expect(f"Return ! OrdinaryDelete({obj}, {key}).")
        return Deletion("valid_index", "delete", test, yes, no)

    def definition(self, obj, key, index, valid):
        desc = self.param("Desc")

        def guard(test):
            return self.match(re.escape("If " + test + " is ") + rf"{BIT}, return {BIT}\.", 2)

        validity = guard(valid)
        limits = []
        for field in ("Configurable", "Enumerable", "Accessor", "Writable"):
            article = "an" if field == "Enumerable" else "a"
            test = (f"IsAccessorDescriptor({desc})" if field == "Accessor" else
                    f"{desc} has {article} [[{field}]] field and {desc}.[[{field}]]")
            limits.append((field, *guard(test)))
        self.expect(f"If {desc} has a [[Value]] field, perform ? TypedArraySetElement("
                    f"{obj}, {index}, {desc}.[[Value]]).", 2)
        self.arm_types[9] = {index: "Number"}
        success, = self.match(rf"Return {BIT}\.", 2)
        self.expect(f"Return ! OrdinaryDefineOwnProperty({obj}, {key}, {desc}).")
        return Definition("set_element", "define_own", validity, tuple(limits), success)

    def method_plan(self):
        key, obj = self.param("P"), self.rule.receiver
        self.expect(f"If {key} is a String, then")
        index = self.typed(f"CanonicalNumericIndexString({key})", "Number|Undefined", 1)
        self.arm_types[2] = {key: "String"}
        guard = f"If {index} is not *undefined*, "
        valid = f"IsValidIntegerIndex({obj}, {index})"
        clause = self.rule.clause
        if clause == INDEX_HAS:
            self.expect(guard + f"return {valid}.", 1)
            self.arm_types[3] = {index: "Number"}
            self.expect(f"Return ? OrdinaryHasProperty({obj}, {key}).")
            return Branch("valid_index", "has")

        self.expect(guard + "then", 1)
        self.arm_types[4] = {index: "Number"}
        if clause == INDEX_OWN:
            return self.own(obj, key, index)
        if clause == INDEX_DEFINE:
            return self.definition(obj, key, index, valid)
        if clause == INDEX_DELETE:
            return self.deletion(obj, key, valid)
        receiver = self.param("Receiver")
        if clause == INDEX_GET:
            self.expect(f"Return TypedArrayGetElement({obj}, {index}).", 2)
            self.expect(f"Return ? OrdinaryGet({obj}, {key}, {receiver}).")
            return Branch("get_element", "get")

        require(clause == INDEX_SET, "unknown indexed method")
        value = self.param("V")
        same, = self.match(re.escape(f"If SameValue({obj}, {receiver}) is ") + BIT + ", then", 2)
        self.expect(f"Perform ? TypedArraySetElement({obj}, {index}, {value}).", 3)
        self.arm_types[5] = {index: "Number"}
        success, = self.match(rf"Return {BIT}\.", 3)
        test, result = self.match(re.escape(f"If {valid} is ") + rf"{BIT}, return {BIT}\.", 2)
        self.arm_types[7] = {index: "Number"}
        self.expect(f"Return ? OrdinarySet({obj}, {key}, {value}, {receiver}).")
        return Assignment("set_element", "set", same, success, test, result)


def read(rule, earlier=False):
    reader = KeyReader(rule, earlier)
    procedure = {CANONICAL: reader.canonical, ORDINARY_OWN: reader.lookup}
    reader.plan = procedure.get(rule.clause, reader.method_plan)()
    reader.finish()
    return reader
