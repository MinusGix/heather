"""Translate the decision trees for ordinary property access.

A scope maps specification names to typed terms. Branches refine an optional
descriptor to a complete one, then to a data or accessor pattern. A read can
also justify an assertion of absence on the same object and key.
"""
from dataclasses import dataclass, replace
import re
from textwrap import indent

from source import PARAMETER, parse


@dataclass(frozen=True)
class Term:
    kind: str
    code: str
    effect: bool = False
    lookup: tuple[str, str] | None = None

    def as_type(self, kind):
        if self.kind != kind or self.effect:
            raise ValueError(f"expected {kind}, got {self.kind} in {self.code}")
        return self.code


ROLES = {"_O_": Term("object", "obj"), "_P_": Term("key", "key"),
         "_V_": Term("value", "value"), "_Receiver_": Term("value", "receiver"),
         "_ownDesc_": Term("optional descriptor", "own_desc")}
ATOMS = {"*true*": Term("bool", "true"), "*false*": Term("bool", "false"),
         "*undefined*": Term("value", "Undefined")}
METHOD = r"(_\w+_)\.\[\[(\w+)\]\]"
META = '<emu-meta effects="user-code">'
OPTION = {"optional descriptor": ("*undefined*", "descriptor", "desc"),
          "optional parent": ("*null*", "parent", "p"),
          "optional function": ("*undefined*", "function", "f")}
NAMES = {"optional descriptor": "own", "optional parent": "parent", "change": "change"}
SIGNATURES = {
    "OrdinaryHasProperty": ("has", ["obj: ℕ", "key: PropertyKey"]),
    "CreateDataProperty": ("create_data_property", ["obj: ℕ", "key: PropertyKey", "value: Value"]),
    "OrdinaryGet": ("get", ["obj: ℕ", "key: PropertyKey", "receiver: Value"]),
    "OrdinarySetWithOwnDescriptor": ("set_with_own_descriptor",
                                    ["key: PropertyKey", "value, receiver: Value", "own_desc: Option<OwnProperty>"]),
    "OrdinarySet": ("set", ["obj: ℕ", "key: PropertyKey", "value, receiver: Value"]),
    "OrdinaryDelete": ("delete", ["obj: ℕ", "key: PropertyKey", "remove: ℕ → PropertyKey → S → S"]),
}


def resolve(scope, name):
    if name not in scope:
        raise ValueError(f"unbound {name!r}")
    return scope[name]


def record(scope, fields, complete):
    pairs = []
    for item in fields.split(", "):
        name, sep, value = item.partition(": ")
        if not sep:
            raise ValueError("expected a descriptor field")
        pairs.append((name, resolve(scope, value)))
    if len(pairs) == 1 and pairs[0][0] == "[[Value]]" and not complete:
        return Term("change", "ValueOnly(" + pairs[0][1].as_type("value") + ")")
    attrs = ["[[Value]]", "[[Writable]]", "[[Enumerable]]", "[[Configurable]]"]
    if len(pairs) != len(attrs) or set(dict(pairs)) != set(attrs):
        raise ValueError("expected a complete data descriptor")
    args = [dict(pairs)[k].as_type("value" if k == "[[Value]]" else "bool") for k in attrs]
    ctor = "DataProperty" if complete else "NewData"
    return Term("descriptor" if complete else "change", f"{ctor}({', '.join(args)})")


def expr(scope, text):
    if text in scope:
        return scope[text]
    if m := re.fullmatch(r"the PropertyDescriptor \{ (.+) \}", text):
        return record(scope, m[1], False)
    if m := re.fullmatch(METHOD, text):
        term = resolve(scope, m[1])
        if term.kind == "descriptor" and m[2] == "Configurable":
            return Term("bool", term.code + ".configurable()")
        if term.kind == "data" and m[2] in ("Value", "Writable"):
            return Term("value", term.code + "_value") if m[2] == "Value" else Term("bool", term.code + "_writable")
        if term.kind == "accessor" and m[2] in ("Get", "Getter", "Set", "Setter"):
            return Term("optional function", term.code + ("_get" if m[2].startswith("G") else "_set"))
        raise ValueError(f"invalid projection {text} from {term.kind}")

    def arg(name, kind):
        return resolve(scope, name).as_type(kind)

    def parent(obj):
        # This suspended computation belongs to O. Only the branch that
        # executes GetPrototypeOf may run it, even if it can throw.
        if resolve(scope, obj) not in (ROLES["_O_"], Term("prototype owner", "obj")):
            raise ValueError("expected the current object's prototype")
        return "prototype"

    if m := re.fullmatch(r"\? " + META + METHOD + r"(?:</emu-meta>\((.*?)\)|\((.*?)\)</emu-meta>)", text):
        target, method, old, new = m.groups()
        args = (old if old is not None else new).split(", ")
        if method == "GetPrototypeOf" and args == [""]:
            return Term("optional parent", parent(target), True)
        key = arg(args[0], "key")
        if method == "GetOwnProperty" and len(args) == 1:
            obj = arg(target, "object")
            return Term("optional descriptor", f"vm.own({obj}, {key})", True, (obj, key))
        if method == "HasProperty" and len(args) == 1:
            return Term("bool", f"{arg(target, 'parent')}.has({key})", True)
        if method == "DefineOwnProperty" and len(args) == 2:
            obj, change = arg(target, "object"), arg(args[1], "change")
            return Term("bool", f"vm.define({obj}, {key}, {change})", True)
        if method in ("Get", "Set") and len(args) == (2 if method == "Get" else 3):
            base = arg(target, "parent")
            rest = ", ".join(arg(a, "value") for a in args[1:])
            return Term("value" if method == "Get" else "bool", f"{base}.{method.lower()}({key}, {rest})", True)
    if m := re.fullmatch(r"\? Call\((_\w+_), ([^, ]+)(?:, « ([^, ]+) »)?\)", text):
        function, receiver = arg(m[1], "function"), arg(m[2], "value")
        args = arg(m[3], "value") if m[3] else ""
        return Term("value", f"vm.call({function}, {receiver}, [{args}])", True)
    if m := re.fullmatch(r"\? CreateDataProperty\((_\w+_), (_\w+_), (_\w+_)\)", text):
        obj, key, value = arg(m[1], "object"), arg(m[2], "key"), arg(m[3], "value")
        return Term("bool", f"vm.create_data_property({obj}, {key}, {value})", True)
    if m := re.fullmatch(r"\? OrdinarySetWithOwnDescriptor\((_\w+_), (_\w+_), (_\w+_), (_\w+_), (_\w+_)\)", text):
        args = [arg(m[2], "key"), arg(m[3], "value"), arg(m[4], "value"),
                arg(m[5], "optional descriptor"), parent(m[1])]
        return Term("bool", f"vm.set_with_own_descriptor({', '.join(args)})", True)
    raise ValueError(f"unsupported object expression {text!r}")


def assertion(scope, text):
    if m := re.fullmatch(r"IsAccessorDescriptor\((_\w+_)\) is \*true\*", text):
        resolve(scope, m[1]).as_type("accessor")
        return
    if m := re.fullmatch(r"(_\w+_) does not currently have a property (_\w+_)", text):
        lookup = resolve(scope, m[1]).as_type("object"), resolve(scope, m[2]).as_type("key")
        if any(term.kind == "absent" and term.lookup == lookup for term in scope.values()):
            return
    raise ValueError(f"unjustified assertion {text!r}")


def match_term(subject, *arms):
    lines = ["match " + subject + " {"]
    for pattern, body in arms:
        if body.startswith(("let ", "if ", "<- ")):
            body = "{\n" + indent(body, "    ") + "\n}"
        lines.append(indent(pattern + " => " + body + ",", "    "))
    return "\n".join(lines + ["}"])


def descriptor_pattern(kind, name, body):
    def field(suffix):
        token = name + "_" + suffix
        return token if re.search(rf"\b{token}\b", body) else "_"

    if kind == "data":
        return f"DataProperty({field('value')}, {field('writable')}, _, _)"
    return f"AccessorProperty({field('get')}, {field('set')}, _, _)"


def decision(step, rest, scope, result, join):
    text = step.text

    def branch(steps, name, term):
        return block(steps, scope | {name: term}, result, join)

    if m := re.fullmatch(r"(_\w+_) is (not )?(\*undefined\*|\*null\*)", text):
        name = m[1]
        subject = resolve(scope, name)
        if subject.kind not in OPTION or OPTION[subject.kind][0] != m[3]:
            raise ValueError(f"invalid absence test for {subject.kind}")
        _, kind, binder = OPTION[subject.kind]
        missing, present = (rest, step.branch) if m[2] else (step.branch, rest)
        absent = Term("absent", "", lookup=subject.lookup)
        # In OrdinarySetWithOwnDescriptor the missing branch can initialize
        # the cell. Share the continuation after both paths have a descriptor.
        if subject.code == "own_desc" and kind == "descriptor":
            complete = branch(present, name, Term(kind, binder))
            otherwise = block(missing, scope | {name: absent}, result, name)
            continuation = "let apply_desc: OwnProperty → Eval<S, Bool> := λ desc => " + complete + ";\n"
            return continuation + match_term("own_desc", ("None", otherwise), ("Some(desc)", "apply_desc(desc)"))
        if subject.code == "existing":
            binder = "current"
        no = branch(missing, name, absent)
        yes = branch(present, name, Term(kind, binder))
        used = binder if re.search(rf"\b{binder}\b", yes) else "_"
        return match_term(subject.code, ("None", no), (f"Some({used})", yes))
    if m := re.fullmatch(r"Is(Data|Accessor)Descriptor\((_\w+_)\) is \*(true|false)\*", text):
        subject = resolve(scope, m[2]).as_type("descriptor")
        positive = (m[1] == "Data") == (m[3] == "true")
        arms = []
        for kind, path in zip(("data", "accessor"), (step.branch, rest) if positive else (rest, step.branch)):
            body = branch(path, m[2], Term(kind, subject))
            arms.append((descriptor_pattern(kind, subject, body), body))
        return match_term(subject, *arms)
    if m := re.fullmatch(r"(_\w+_) is (not )?an Object", text):
        subject = resolve(scope, m[1]).as_type("value")
        yes, no = (rest, step.branch) if m[2] else (step.branch, rest)
        return match_term(subject, ("Object(id)", branch(yes, m[1], Term("object", "id"))),
                          ("_", block(no, scope, result, join)))
    if m := re.fullmatch(r"(.+) is \*(true|false)\*", text):
        guard = expr(scope, m[1]).as_type("bool")
        cond = guard if m[2] == "true" else "! " + guard
        yes, no = (block(path, scope, result, join) for path in (step.branch, rest))
        if "\n" in yes:
            return f"if {cond} {{\n{indent(yes, '    ')}\n}} else {{\n{indent(no, '    ')}\n}}"
        return f"if {cond} {{\n    return {yes};\n}}\n{no}"
    raise ValueError(f"unsupported condition {text!r}")


def block(steps, scope, result, join=None):
    body = []
    for i, step in enumerate(steps):
        rest = steps[i + 1:]
        text = step.text
        try:
            if step.branch:
                body.append(decision(step, rest, scope, result, join))
                return "\n".join(body)
            if text.startswith("Return ") and not rest:
                answer = expr(scope, text.removeprefix("Return "))
                if answer.kind != result:
                    raise ValueError(f"expected {result} return, got {answer.kind}")
                body.append(answer.code if answer.effect else "Eval::pure(" + answer.code + ")")
                return "\n".join(body)
            if text.startswith("Assert: "):
                assertion(scope, text.removeprefix("Assert: "))
                continue
            if m := re.fullmatch(r"Set (_\w+_) to the PropertyDescriptor \{ (.+) \}", text):
                if not join or m[1] != join or rest:
                    raise ValueError("unexpected descriptor update")
                body.append("apply_desc(" + record(scope, m[2], True).code + ")")
                return "\n".join(body)
            binding = {}
            if m := re.fullmatch(r"Let (" + PARAMETER.pattern + r") be (.+)", text):
                term = expr(scope, m[2])
                if m[1] in scope:
                    raise ValueError(f"shadowed binding {m[1]}")
                if term.kind == "optional function":
                    # The accessor match already binds this projection.
                    scope = scope | {m[1]: term}
                    continue
                if term.kind not in NAMES:
                    raise ValueError(f"unsupported binding {text}")
                local = NAMES[term.kind]
                if term.lookup and term.lookup[0] == "id":
                    local = "existing"
                if any(t.code == local for t in scope.values()):
                    raise ValueError(f"duplicate binding {local}")
                op = "<-" if term.effect else ":="
                body.append(f"let {local} {op} {term.code};")
                binding[m[1]] = replace(term, effect=False, code=local)
            elif m := re.fullmatch(r"Remove the own property with name (_\w+_) from (_\w+_)", text):
                remove = resolve(scope, "remove").as_type("mutation")
                key = resolve(scope, m[1]).as_type("key")
                obj = resolve(scope, m[2]).as_type("object")
                term = Term("unit", f"Eval::modify({remove}({obj}, {key}))", True)
                body.append("<- " + term.code + ";")
            elif text.startswith("Perform "):
                term = expr(scope, text.removeprefix("Perform "))
                if not term.effect:
                    raise ValueError("expected an effect")
                body.append("<- " + term.code + ";")
            else:
                raise ValueError(f"unexpected object step {text!r}")
            if term.effect:
                # Even an optional descriptor which hasn't yet been tested
                # can no longer witness absence after an intervening call.
                scope = {name: replace(t, lookup=None) for name, t in scope.items()}
            scope = scope | binding
        except ValueError as error:
            raise ValueError(f"step {step.number}: {error}") from error
    raise ValueError("missing return")


def ordinary(algorithm):
    scope = ATOMS | {name: ROLES[role] for name, role in algorithm.parameters}
    name, arguments = SIGNATURES[algorithm.name]
    if name == "delete":
        scope["remove"] = Term("mutation", "remove")
    result = "value" if name == "get" else "bool"
    if name == "set_with_own_descriptor":
        # Here O is used only to obtain its prototype. Reject any other
        # operation on it until the method receives an object id as well.
        scope[algorithm.parameters[0][0]] = Term("prototype owner", "obj")
    fields = ["vm: Ordinary<S>", *arguments]
    if name in ("create_data_property", "delete"):
        args = ", ".join(fields)
    else:
        fields.append("prototype: Eval<S, Option<InternalMethods<S>>>")
        args = "\n    " + ",\n    ".join(fields) + ",\n"
    body = block(parse(algorithm), scope, result)
    return (f"fn Ordinary::{name}<S>({args}) → Eval<S, {result.title()}> {{\n"
            + indent(body, "    ") + "\n}")
