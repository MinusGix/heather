"""A module observes its own namespace across initialization and writes."""
from dataclasses import dataclass
from itertools import product
import json

from probe_results import Probe, bit


BODY = """import * as me from "./self.mjs";
export * as s from "./self.mjs";
globalThis.inspectExport(me, 0);
export let x = -0;
globalThis.inspectExport(me, 1);
x = +0;
globalThis.inspectExport(me, 2);
x = NaN;
globalThis.inspectExport(me, 3);
x = undefined;
globalThis.inspectExport(me, 4);
"""
PHASES = ("uninitialized", "-0", "+0", "nan", "undef")
KEYS = {"x": "StringKey(x)", "s": "StringKey(self_name)", "y": "StringKey(missing)",
        "tag": "tag", "other": "SymbolKey(1)"}
VALUES = {"-0": "Number(JSNumber::zero(true))", "+0": "Number(JSNumber::zero(false))",
          "nan": "Number(JSNumber::nan)", "undef": "Undefined", "self": "Object(1)", "label": "label",
          "yes": "Boolean(true)", "no": "Boolean(false)", "null": "Null"}


def optional(fields, key):
    return f"Some({bit(fields[key])})" if key in fields else "None"


def descriptor(items):
    fields = dict(items)
    if not fields.keys() <= {"value", "writable", "enumerable", "configurable", "get", "set"}:
        raise ValueError("unexpected descriptor field")
    write = optional(fields, "writable")
    kind = "GenericFields"
    if "get" in fields or "set" in fields:
        if ("writable" in fields or "value" in fields or
                any(fields[k] != "undef" for k in ("get", "set") if k in fields)):
            raise ValueError("expected only undefined accessors")
        if "get" in fields:
            setter = "Some(None)" if "set" in fields else "None"
            kind = f"GetterField(None, {setter})"
        else:
            kind = "SetterField(None)"
    elif "value" in fields:
        kind = f"ValueField({VALUES[fields['value']]}, {write})"
    elif "writable" in fields:
        kind = f"WritableField({bit(fields['writable'])})"
    return f"PropertyDescriptor::mk({kind}, {optional(fields, 'enumerable')}, {optional(fields, 'configurable')})"


@dataclass(frozen=True)
class Case:
    phase: str
    method: str
    key: str = ""
    edit: tuple = ()

    def input(self):
        return [PHASES.index(self.phase), self.method, self.key, dict(self.edit), BODY]

    def install(self, child):
        (child / "self.mjs").write_text(BODY, encoding="utf-8")
        return self.input()[:-1] + [None, f"./{child.name}/self.mjs"]

    def term(self):
        current = "None" if self.phase == "uninitialized" else f"Some({VALUES[self.phase]})"
        if self.method in ("Has", "Delete", "Get", "Own"):
            action = f"{self.method}({KEYS[self.key]})"
        elif self.method in ("Set", "SetHere"):
            action = f"Set({KEYS[self.key]}, {VALUES['+0']}, {bit(self.method == 'Set')})"
        elif self.method == "Receive":
            action = f"Receive({KEYS[self.key]}, {VALUES[dict(self.edit)['value']]})"
        elif self.method in ("Super", "Setter"):
            action = f"{self.method}({VALUES[dict(self.edit)['value']]})"
        elif self.method == "Define":
            action = f"Define({KEYS[self.key]}, {descriptor(self.edit)})"
        else:
            action = {"KeepParent": "SetParent(None)", "ChangeParent": "SetParent(Some(2))",
                      "Keys": "Keys", "Parent": "Parent", "Extensible": "Extensible", "Prevent": "Prevent"}[self.method]
        return f"observe({current}, {action})"


def edits():
    # All assignments of absent/true/false to each flag.
    for bits in product((None, True, False), repeat=3):
        yield tuple((k, v) for k, v in zip(("writable", "enumerable", "configurable"), bits) if v is not None)
    for val in ("-0", "+0", "nan", "undef", "self", "label"):
        yield (("value", val),)
        yield (("value", val), ("writable", True), ("enumerable", True), ("configurable", False))
    yield (("get", "undef"),)
    yield (("set", "undef"),)
    yield (("get", "undef"), ("set", "undef"))


QUOTED = (
    ("2", "10"),
    ("2", "10", "", "002", "\U00010000", "\ue000"),
    ("0", "00", "1", "01"),
    ("02", "2", "20", "3", "100"),
    ("5", "4294967294", "4294967295", "Z"),
    ("4294967295", "4294967296", "5", "Z"),
    ("-0", "0", "+0", "1.0"),
    ("default", "__proto__", "1"),
    ("tag", "s", "x"),
    ("\ue000", "\U00010000"),
    ("\U0001f600", "\ufffd", "\ud7ff"),
    ("\u00e9", "e\u0301", "e"),
    ("a", "a\u0000", "a0", "aa"),
    ("", "$", "_", "A", "a"),
)


def less(lo, hi):
    # Choose the shorter computation: compare up from zero, or
    # prove the inequality using the difference between the bounds.
    if lo >= hi:
        raise ValueError("expected a strict increase")
    return "le_of_leb(Refl())" if lo < hi - lo else "by omega"


def text_term(name):
    raw = name.encode("utf-16-be")
    units = [int.from_bytes(raw[i:i + 2], "big") for i in range(0, len(raw), 2)]
    literals = [f"unit({n}, {less(n, 65536)})" for n in units]
    return "JSString::units([" + ", ".join(literals) + "])"


@dataclass(frozen=True)
class Order:
    names: tuple

    def term(self):
        return "ordered(" + names(self.names) + ")"

    def input(self):
        exports = ", ".join("x as " + json.dumps(name) for name in self.names)
        body = ('import * as me from "./self.mjs";\nexport { ' + exports + ' };\n'
                'globalThis.inspectExport(me, 0);\nlet x;\n')
        return [0, "Order", "", {}, body]

    def install(self, child):
        *args, body = self.input()
        (child / "self.mjs").write_text(body, encoding="utf-8")
        return [*args, None, f"./{child.name}/self.mjs"]


def validate(inputs, results):
    # A syntax failure on even the single quoted identifier is a
    # feature omission only if every quoted export fails to parse.
    for engine, rows in results.items():
        if None in rows:
            if not any(case == Order(("x",)) for case in inputs):
                raise ValueError(f"{engine}: missing quoted name control")
            for case, row in zip(inputs, rows, strict=True):
                if isinstance(case, Order) != (row is None):
                    raise ValueError(f"{engine}: inconsistent syntax failure for {case}")
            print(f"{engine}: string literal export names unsupported", flush=True)


def cases():
    for phase in PHASES:
        for method in ("Get", "Own", "Has", "Delete", "Set"):
            yield Case(phase, method, "x")
        yield Case(phase, "SetHere", "x")
        for method, val in product(("Receive", "Super", "Setter"), PHASES[1:]):
            yield Case(phase, method, "x", (("value", val),))
        for edit in edits():
            yield Case(phase, "Define", "x", edit)
        yield Case(phase, "Keys")
    for key in ("s", "tag", "y", "other"):
        for method in ("Get", "Own", "Has", "Delete", "Set"):
            yield Case("uninitialized", method, key)
        yield Case("uninitialized", "SetHere", key)
        for val in ("+0", "self", "label"):
            yield Case("uninitialized", "Receive", key, (("value", val),))
        for edit in edits():
            yield Case("uninitialized", "Define", key, edit)
    for method in ("Parent", "KeepParent", "ChangeParent", "Extensible", "Prevent"):
        yield Case("uninitialized", method)
    yield Order(("x",))
    for names in QUOTED:
        yield Order(names)
        yield Order(names[::-1])


def decode(row):
    if not isinstance(row, list):
        raise ValueError("expected a namespace result")
    match row:
        case ["syntax"]:
            return None
        case ["ordered", list(keys)] if all(k is None or isinstance(k, str) for k in keys):
            items = ["tag" if k is None else f"StringKey({symbolic(k)})" for k in keys]
            return "OwnKeys([" + ", ".join(items) + "])"
        case ["value", str(name)] if name in VALUES:
            return f"Normal({VALUES[name]})"
        case ["data", str(name), w, e, c] if name in VALUES:
            return f"Descriptor({VALUES[name]}, {bit(w)}, {bit(e)}, {bit(c)})"
        case ["missing"]:
            return "Missing"
        case ["throw", ("ReferenceError" | "TypeError") as error]:
            return f"Raised({error})"
        case ["keys", list(keys)] if all(isinstance(k, str) and k in KEYS for k in keys):
            return "OwnKeys([" + ", ".join(KEYS[k] for k in keys) + "])"
    raise ValueError(f"unexpected namespace observation: {row!r}")


def predict(case):
    # Proposals only. The kernel checks one equation per observation.
    if isinstance(case, Order):
        return decode(["ordered", [*sorted(case.names, key=lambda s: s.encode("utf-16-be")), None]])
    method, key = case.method, case.key
    if not key:
        if method == "Keys":
            return decode(["keys", ["s", "x", "tag"]])
        if method == "Parent":
            return decode(["value", "null"])
        return decode(["value", "yes" if method in ("KeepParent", "Prevent") else "no"])
    value = {"x": case.phase, "s": "self", "tag": "label"}.get(key)
    if method in ("Get", "Own", "Define", "Receive", "Super") and value == "uninitialized":
        return decode(["throw", "ReferenceError"])
    if method in ("Receive", "Super", "Setter"):
        arg = dict(case.edit)["value"]
        if method == "Receive":
            return decode(["value", "yes" if value == arg and key != "tag" else "no"])
        if method == "Super" and value != arg:
            return decode(["throw", "TypeError"])
        return decode(["value", arg])
    if method == "Get":
        return decode(["value", value or "undef"])
    flags = key != "tag"
    if method == "Own":
        return decode(["data", value, flags, flags, False] if value else ["missing"])
    fields = {"value": value, "writable": flags, "enumerable": flags, "configurable": False}
    result = {"Has": value is not None, "Delete": value is None, "Set": False, "SetHere": False,
              "Define": value is not None and all(fields.get(k) == v for k, v in case.edit)}
    return decode(["value", "yes" if result[method] else "no"])


def summarize(misses, details=False):
    # Keep the wire terms canonical, but use the actual export names
    # when displaying differences in a console.
    groups = {}
    for case, actual in misses:
        key = "Order" if isinstance(case, Order) else case.method
        groups.setdefault(key, []).append((case, actual))
    for method, group in groups.items():
        if not details:
            noun = "difference" if len(group) == 1 else "differences"
            yield f"  {len(group)} {noun} for {method}. First example"
        for case, actual in group if details else group[:1]:
            expected = predict(case)
            if isinstance(case, Order):
                for name in case.names:
                    ref = f"StringKey({symbolic(name)})"
                    expected = expected.replace(ref, json.dumps(name))
                    actual = actual.replace(ref, json.dumps(name))
            yield f"  FAIL {case!a} expected {expected}, got {actual}"


def symbolic(name):
    return "u_" + name.encode("utf-16-be").hex()


def names(items):
    return "[" + ", ".join(map(symbolic, items)) + "]"


def prelude(inputs):
    # Share literals between the input and both sides of each order proof.
    keys = {name for case in inputs if isinstance(case, Order) for name in case.names}
    return [f"    fn {symbolic(key)} → JSString {{ {text_term(key)} }}" for key in sorted(keys)]


def before(first, second):
    a, b = first.encode("utf-16-be"), second.encode("utf-16-be")
    common = 0
    while common < min(len(a), len(b)) and a[common:common+2] == b[common:common+2]:
        common += 2
    if common == len(b):
        raise ValueError("expected distinct names in increasing order")
    if common == len(a):
        proof = "Triv"
    else:
        lo = int.from_bytes(a[common:common+2], "big")
        hi = int.from_bytes(b[common:common+2], "big")
        proof = f"Inl({less(lo, hi)})"
    for _ in range(common // 2):
        proof = f"Inr(⟨Refl(), {proof}⟩)"
    return proof


def certificate(case):
    if not isinstance(case, Order):
        return ["    { Refl() }"]
    xs = case.names
    ys = sorted(xs, key=lambda s: s.encode("utf-16-be"))
    lines = ["    {", f"        have sorted_0 := last_key({symbolic(ys[-1])});"]
    for i, (a, b) in enumerate(reversed(list(zip(ys, ys[1:])))):
        rest = ys[len(ys)-i:]
        lines.append(f"        have sorted_{i+1} := next_key({symbolic(a)}, {symbolic(b)}, {names(rest)}, "
                     f"{before(a, b)}, sorted_{i});")
    lines.append("        have perm_0 := Perm::refl(([]: List<JSString>));")
    suffix = []
    for i, a in enumerate(reversed(xs)):
        pos = sum(b.encode("utf-16-be") < a.encode("utf-16-be") for b in suffix)
        tail = xs[len(xs)-i:]
        lines.append(f"        have perm_{i+1} := position({symbolic(a)}, {names(suffix[:pos])}, "
                     f"{names(suffix[pos:])}, {names(tail)}, perm_{i});")
        suffix.insert(pos, a)
    lines.append(f"        certify_keys({names(xs)}, {names(ys)}, perm_{len(xs)}, sorted_{len(xs)-1})")
    return [*lines, "    }"]


PROBE = Probe("namespace-methods", "namespaces", "namespace_trial", "Module::NamespaceTrial",
              certificate=certificate, prelude=prelude)
