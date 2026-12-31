"""Translate Property Descriptor classification and completion.

The updated record is the observable result of CompletePropertyDescriptor.
The source returns the internal token ~unused~ after mutating its argument.
"""
from dataclasses import dataclass
import re

from descriptor_schema import FIELDS, vocabulary
from references import Reader
from source import (DESC_ACCESS, DESC_COMPLETE, DESC_DATA, DESC_GENERIC, DESCRIPTOR_CLASS,
                    PARAMETER)
from structured import require


METHOD = {"Value": "value()", "Writable": "writable()", "Get": "getter()", "Set": "setter()",
          "Enumerable": "enumerable", "Configurable": "configurable"}
PREDICATES = {DESC_ACCESS: "is_accessor", DESC_DATA: "is_data", DESC_GENERIC: "is_generic"}
BIT = r"\*(true|false)\*"


def earlier_headers(headers):
    return {k: v.replace("a Property Descriptor,", "a Property Descriptor or *undefined*,")
            if k in DESCRIPTOR_CLASS else v for k, v in headers.items()}


@dataclass(frozen=True)
class Predicate:
    # Each guard tests field presence or the result of another classifier.
    guards: tuple[tuple[str, str], ...]
    fallback: str
    absent: str = ""


@dataclass(frozen=True)
class Complete:
    defaults: tuple[str, ...]
    condition: tuple[str, str]


class DescriptorReader(Reader):
    def __init__(self, rule):
        super().__init__(rule)
        self.desc = self.names["_Desc_"]
        self.fields = vocabulary(self.lines)
        if rule.attributes:
            self.fields.update(Get=rule.attributes.getter, Set=rule.attributes.setter)

    def field(self, key):
        return "[[" + self.fields[key] + "]]"

    def predicate(self, key, earlier):
        absent = ""
        if earlier:
            absent, = self.match(re.escape(f"If {self.desc} is *undefined*, return ") + BIT + r"\.")
        tests = []
        if key == DESC_GENERIC:
            for k in (DESC_ACCESS, DESC_DATA):
                call = f"{DESCRIPTOR_CLASS[k]}({self.desc})"
                result, = self.match(re.escape(f"If {call} is *true*, return ") + BIT + r"\.")
                tests.append((k, result))
        else:
            for field in {DESC_ACCESS: ("Get", "Set"), DESC_DATA: ("Value", "Writable")}[key]:
                guard = f"If {self.desc} has a {self.field(field)} field, return "
                result, = self.match(re.escape(guard) + BIT + r"\.")
                tests.append((field, result))
        other, = self.match(rf"Return {BIT}\.")
        return Predicate(tuple(tests), other, absent)

    def complete(self):
        parts = [re.escape(self.field(k) + ": ") + (BIT if k in ("Writable", "Enumerable", "Configurable")
                                                    else r"\*undefined\*") for k in FIELDS]
        record = r"Let (" + PARAMETER.pattern + r") be the Record \{ " + ", ".join(parts) + r" \}\."
        like, write, enum, conf = self.match(record)
        require(like not in self.bound, "duplicate default record binding")
        first = f"If IsGenericDescriptor({self.desc}) is "
        second = f" or IsDataDescriptor({self.desc}) is "
        condition = self.match(re.escape(first) + BIT + re.escape(second) + BIT + ", then")

        def fill(key, depth):
            attr = self.field(key)
            article = "an" if key == "Enumerable" else "a"
            self.expect(f"If {self.desc} does not have {article} {attr} field, "
                        f"set {self.desc}.{attr} to {like}.{attr}.", depth)

        fill("Value", 1)
        fill("Writable", 1)
        self.expect("Else,")
        fill("Get", 1)
        fill("Set", 1)
        fill("Enumerable", 0)
        fill("Configurable", 0)
        self.expect("Return ~unused~.")
        return Complete(("Undefined", write, "None", "None", enum, conf), condition)


def read(rule, earlier=False):
    reader = DescriptorReader(rule)
    plan = reader.complete() if rule.clause == DESC_COMPLETE else reader.predicate(rule.clause, earlier)
    reader.finish()
    return plan


def name(key):
    return "complete" if key == DESC_COMPLETE else PREDICATES[key]


def body(plan):
    if isinstance(plan, Predicate):
        def test(key):
            if key in METHOD:
                return "d." + METHOD[key] + ".is_some()"
            return f"d.{name(key)}()"

        branches = "".join(f"if {test(k)} {{ {out} }} else " for k, out in plan.guards)
        value = branches + "{ " + plan.fallback + " }"
        if plan.absent:
            return f"""match arg {{
        None => {plan.absent},
        Some(d) => {value},
    }}"""
        return value

    def fill(key):
        return f"d.{METHOD[key]}.unwrap_or({plan.defaults[FIELDS.index(key)]})"

    def condition(key, polarity):
        return ("" if polarity == "true" else "! ") + f"d.{name(key)}()"

    guards = [condition(k, p) for k, p in zip((DESC_GENERIC, DESC_DATA), plan.condition, strict=True)]
    return f"""let e := {fill("Enumerable")};
    let c := {fill("Configurable")};
    if {guards[0]} || {guards[1]} {{
        DataProperty({fill("Value")}, {fill("Writable")}, e, c)
    }} else {{
        AccessorProperty({fill("Get")}, {fill("Set")}, e, c)
    }}"""


def definition(key, plan, prefix=""):
    arg = "arg: Option<PropertyDescriptor>" if isinstance(plan, Predicate) and plan.absent else "d: PropertyDescriptor"
    result = "OwnProperty" if key == DESC_COMPLETE else "Bool"
    return f"""fn PropertyDescriptor::{prefix}{name(key)}({arg}) → {result} {{
    {body(plan)}
}}"""


def compare(rule, plan, prefix="candidate_"):
    k = name(rule.clause)
    arg = "Some(d)" if isinstance(plan, Predicate) and plan.absent else "d"
    return f"""// {rule.label}
{definition(rule.clause, plan, prefix)}

theorem PropertyDescriptor::compare_{prefix}{k}(d: PropertyDescriptor):
    PropertyDescriptor::{prefix}{k}({arg}) = d.{k}()
{{
    Refl()
}}"""
