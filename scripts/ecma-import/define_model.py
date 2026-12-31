"""Read definition as a single conditional update of one property.

A Definition is a command, interpreted once at the requested object and
key. This factors out the two _O_ tests. Neither creating a new property
nor replacing attributes runs ECMAScript code. Validation with undefined
as the object can therefore discard the command and keep just the Boolean.
"""
from dataclasses import dataclass
import re

from descriptor_model import BIT, DescriptorReader
from source import COMPATIBLE_DESC, DEFINE_ORDINARY, PARAMETER, VALIDATE_DESC
from structured import require

DEFAULT = '<emu-xref href="#table-object-property-attributes">default value</emu-xref>'
VALIDATE = "ValidateAndApplyPropertyDescriptor"
VAR = "(" + PARAMETER.pattern + ")"


@dataclass(frozen=True)
class Validation:
    defaults: tuple[str, ...]
    closed: str
    empty: str
    configurable: tuple[str, str]
    enumerable: str
    kind: str
    getter: str
    setter: str
    writable: tuple[str, str]


@dataclass(frozen=True)
class Delegate:
    operation: str
    target: bool


class DefinitionReader(DescriptorReader):
    def __init__(self, rule, earlier):
        super().__init__(rule)
        self.rule = rule
        self.earlier = earlier
        self.types = {}
        self.after = {}

    def compatible(self):
        ext, current = self.names["_Extensible_"], self.names["_Current_"]
        self.expect(f'Return {VALIDATE}(*undefined*, *""*, {ext}, {self.desc}, {current}).')
        return Delegate(VALIDATE, False)

    def ordinary(self):
        obj, key = self.names["_O_"], self.names["_P_"]
        method = f'<emu-meta effects="user-code">{obj}.[[GetOwnProperty]]'
        call = method + (f"</emu-meta>({key})" if self.earlier else f"({key})</emu-meta>")
        current = self.bind("? " + call)
        ext = self.bind(f"? IsExtensible({obj})")
        self.types = {current: "Descriptor|Undefined", ext: "Boolean"}
        self.expect(f"Return {VALIDATE}({obj}, {key}, {ext}, {self.desc}, {current}).")
        return Delegate(VALIDATE, True)

    def value(self, d, key):
        return d + "." + self.field(key)

    def tail(self, accessor, replace):
        a, b = ("Get", "Set") if accessor else ("Value", "Writable")
        names = f"{self.field(a)} and {self.field(b)}" if replace else (
            f"{self.field(a)}, {self.field(b)}, [[Enumerable]], and [[Configurable]]")
        return (f"whose {names} attributes are set to the value of the corresponding field in {self.desc} "
                f"if {self.desc} has that field, or to the attribute's {DEFAULT} otherwise.")

    def creation(self):
        for accessor in (True, False):
            if accessor:
                self.expect(f"If IsAccessorDescriptor({self.desc}) is *true*, then", 1)
            else:
                self.expect("Else,", 1)
            kind = "an own accessor" if accessor else "an own data"
            self.expect(f"Create {kind} property named {self.key} of object {self.obj} "
                        + self.tail(accessor, False), 2)
        self.expect("Return *true*.", 1)

    def replacement(self, accessor):
        # The two inline let alternatives bind the same local. The other
        # replacement arm is a separate scope and can reuse these names.
        flags = []
        for k in ("Configurable", "Enumerable"):
            article = "a" if self.earlier or k == "Configurable" else "an"
            start = re.escape(f"If {self.desc} has {article} {self.field(k)} field, let ")
            mid = re.escape(f" be {self.value(self.desc, k)}; else let ")
            end = re.escape(f" be {self.value(self.current, k)}.")
            left, right = self.match(start + VAR + mid + VAR + end, 2)
            require(left == right and left not in self.bound and left not in flags, "invalid flag binding")
            flags.append(left)
        c, e = flags
        kind = "an accessor" if accessor else "a data"
        self.expect(f"Replace the property named {self.key} of object {self.obj} with {kind} property "
                    f"whose [[Configurable]] and [[Enumerable]] attributes are set to {c} and {e}, respectively, "
                    "and " + self.tail(accessor, True), 2)

    def update(self):
        d, p = self.desc, self.current
        self.expect(f"If {self.obj} is not *undefined*, then")
        self.expect(f"If IsDataDescriptor({p}) is *true* and IsAccessorDescriptor({d}) is *true*, then", 1)
        self.replacement(True)
        self.expect(f"Else if IsAccessorDescriptor({p}) is *true* and IsDataDescriptor({d}) is *true*, then", 1)
        self.replacement(False)
        self.expect("Else,", 1)
        if self.earlier:
            self.expect(f"For each field of {d}, set the corresponding attribute of the property named "
                        f"{self.key} of object {self.obj} to the value of the field.", 2)
        else:
            text = self.take(2)
            m = re.match("For each field name " + VAR + " ", text)
            require(m and m[1] not in self.bound, "expected a fresh descriptor field name")
            f = m[1]
            require(text == f"For each field name {f} of {d}, set the attribute named {f} of the property named "
                    f"{self.key} of object {self.obj} to the value of {d}'s {f} field.", "changed field update")
        self.expect("Return *true*.")

    def validation(self):
        self.obj, self.key = self.names["_O_"], self.names["_P_"]
        self.current = self.names["_current_"]
        p, d = self.current, self.desc

        def on(condition, depth):
            return self.match(re.escape("If " + condition + ", return ") + BIT + r"\.", depth)[0]

        def flag(k, depth):
            test = f"If {d} has a {self.field(k)} field and {self.value(d, k)} is "
            return self.match(re.escape(test) + BIT + ", return " + BIT + r"\.", depth)

        def changed(k):
            test = f"{d} has a {self.field(k)} field and SameValue({self.value(d, k)}, {self.value(p, k)})"
            return on(test + " is *false*", 2)

        self.expect(f"Assert: {self.key} is a property key.")
        self.expect(f"If {p} is *undefined*, then")
        closed = on(self.names["_extensible_"] + " is *false*", 1)
        self.expect(f"If {self.obj} is *undefined*, return *true*.", 1)
        self.creation()
        self.expect(f"Assert: {p} is a fully populated Property Descriptor.")
        self.after[self.index] = {p: "Descriptor"}
        empty = on(f"{d} does not have any fields", 0)
        self.expect(f"If {p}.[[Configurable]] is *false*, then")
        conf = flag("Configurable", 1)
        enum = on(f"{d} has an [[Enumerable]] field and {d}.[[Enumerable]] is not {p}.[[Enumerable]]", 1)
        kind = on(f"IsGenericDescriptor({d}) is *false* and IsAccessorDescriptor({d}) "
                  f"is not IsAccessorDescriptor({p})", 1)
        self.expect(f"If IsAccessorDescriptor({p}) is *true*, then", 1)
        get, put = changed("Get"), changed("Set")
        self.expect(f"Else if {p}.[[Writable]] is *false*, then", 1)
        writable = flag("Writable", 2)
        self.expect("NOTE: SameValue returns *true* for *NaN* values which may be distinguishable by other means. "
                    f"Returning here ensures that any existing property of {self.obj} remains unmodified.", 2)
        self.expect(f"If {d} has a [[Value]] field, return SameValue({d}.[[Value]], {p}.[[Value]]).", 2)
        self.update()
        return Validation(self.rule.attributes.defaults, closed, empty, conf, enum, kind, get, put, writable)


def read(rule, earlier=False):
    reader = DefinitionReader(rule, earlier)
    reader.plan = {VALIDATE_DESC: reader.validation, COMPATIBLE_DESC: reader.compatible,
                   DEFINE_ORDINARY: reader.ordinary}[rule.clause]()
    reader.finish()
    return reader
