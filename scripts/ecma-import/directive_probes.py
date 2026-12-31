"""Check writes after actual directive prologues in functions, classes and eval.

Each fragment emits both JavaScript text and a classified token boundary.
The projections and insertion decisions are evaluated in Heather. The
Python prediction only proposes the right sides of checked equations.
"""
from dataclasses import dataclass
import json

from probe_results import Probe, bit, compare


SCENES = ("Locked", "Writable", "LockOnRight", "ReadOnlyAccessor", "Setter", "FailSetter", "FailRight")
DOUBLE = '"use strict"'
SINGLE = "'use strict'"
ESCAPE = r'"\x75se strict"'
LINE = '"use st\\\nrict"'
WIDE = '"use\u00a0strict"'
MARK = '"mark"'


def points(text):
    return f"Strict::token({json.dumps(text, ensure_ascii=False)})"


@dataclass(frozen=True)
class Part:
    text: str
    gap: str = ""
    after: str | None = ";"

    def js(self):
        return self.text + self.gap + (self.after or "")

    def term(self):
        if self.after is None:
            return "NonLiteral"
        token = points(self.text)
        if self.after == ";":
            return f"Written({token})"
        kind = "Continued" if self.after else "Unmarked"
        return f"{kind}({token}, {points(self.gap)})"

    def bare(self):
        if self.after == "":
            # These fragments always precede a further statement.
            if not any(c in self.gap for c in "\r\n\u2028\u2029"):
                raise SyntaxError("missing separator")
            return True
        return self.after == ";"


def other(text):
    return Part(text, after=None)


def auto(gap, token=DOUBLE):
    return Part(token, gap, "")


TEXT = {
    "empty": (),
    "double": (Part(DOUBLE),),
    "single": (Part(SINGLE),),
    "asi": (auto("\n"),),
    "comment": (auto(" //b\n"),),
    "lf-comment": (auto("/*\n*/"),),
    "cr": (auto("\r"),),
    "crlf": (auto("\r\n"),),
    "ls": (auto("\u2028"),),
    "ps": (auto("\u2029"),),
    "ps-comment": (auto("/*a\u2029b*/"),),
    "with-semicolon": (Part(DOUBLE, "/*\n*/"),),
    "space": (auto(" "),),
    "same-line": (auto("/**/"),),
    "nbsp-gap": (auto("\u00a0"),),
    "nel-comment": (auto("/*\u0085*/"),),
    "escaped": (Part(ESCAPE),),
    "line": (Part(LINE),),
    "nbsp": (Part(WIDE),),
    "unicode": (Part(r'"\u0075se strict"'),),
    "parens": (other("(" + DOUBLE + ");"),),
    "template": (other("`use strict`;"),),
    "indexed": (Part(DOUBLE, "\n", "[0];"),),
    "split": (Part(DOUBLE), other("[0];")),
    "index-comment": (Part(DOUBLE, "/*\n*/", "[0];"),),
    "member": (Part(DOUBLE, "\n", ".length;"),),
    "sum": (Part(DOUBLE, "\n", '+ "";'),),
    "empty-statement": (other(";"), Part(DOUBLE)),
    "late": (other("0;"), Part(DOUBLE)),
    "prefix": (auto("\n", MARK), auto("\n", SINGLE)),
    "missing-first": (auto(" ", MARK), Part(DOUBLE)),
    "missing-late": (other("0;"), auto(" ")),
    "duplicate": (Part(DOUBLE), Part(SINGLE)),
    "later": (Part(ESCAPE), Part(SINGLE)),
    "blocked": (Part(MARK), other("0;"), auto("\n", SINGLE)),
}


# The trailing void keeps a following wrapped expression from
# continuing the fragment. In each next-token test,
# the write starts with globalThis or return and needs no fence.
TEXT = {name: (*body, other("void 0;\n")) for name, body in TEXT.items()}
TEXT["before-write"] = (auto("\n"),)
NEXT = {
    "block": "{}",
    "bang": "!true;",
    "tilde": "~0;",
    "name": "globalThis;",
    "this": "this;",
    "null": "null;",
    "bool": "true;",
    "number": "0;",
    "if": "if (false) {}",
    "new": "new Object;",
    "typeof": "typeof 0;",
    "delete": "delete ({}).x;",
    "debugger": "debugger;",
}
for name, text in NEXT.items():
    TEXT["before-" + name] = (auto("\n"), other(text))
    TEXT["explicit-" + name] = (Part(DOUBLE), other(text))


def source(name):
    return "".join(p.js() for p in TEXT[name])


def parts(name):
    # The last item is the return or assignment itself.
    items = [p.term() for p in TEXT[name]]
    return "[" + ", ".join(items + ["NonLiteral"]) + "]"


def layer(kind, name):
    if kind in ("arrow", "closure"):
        return f"Body({parts(name)})"
    if kind in ("direct", "indirect"):
        return f"EvalText({parts(name)}, {bit(kind == 'direct')})"
    if kind == "dynamic":
        return f"ConstructorText({parts(name)})"
    if kind == "class" and name == "empty":
        return "InsideClass"
    raise ValueError("unknown strictness layer")


@dataclass(frozen=True)
class Case:
    scene: str
    script: str
    path: tuple[tuple[str, str], ...]

    def input(self):
        return [self.scene, source(self.script), [[k, source(n)] for k, n in self.path]]

    def syntax(self):
        steps = ", ".join(layer(k, n) for k, n in self.path)
        return f"Source::mk({parts(self.script)}, [{steps}])"

    def name(self):
        return "script_" + "_".join([self.script] + [k + "_" + n for k, n in self.path]).replace("-", "_")

    def term(self):
        return f"run({self.scene}, {self.name()}, caller)"


def contexts():
    for name in TEXT:
        yield name, ()
        yield "empty", (("closure", name),)
    for name in ("empty", "double", "escaped", "later", "asi", "space"):
        for kind in ("arrow", "direct", "indirect", "dynamic"):
            yield "empty", ((kind, name),)
            yield "single", ((kind, name),)
    for name in ("empty", "double"):
        for outer in ("closure", "direct", "indirect", "dynamic", "class"):
            yield name, (("direct", "escaped"), ("arrow", "empty"), (outer, "empty"))
    yield "empty", (("class", "empty"),)
    yield "double", (("indirect", "empty"), ("closure", "double"))


def cases():
    return [Case(scene, script, path) for script, path in contexts() for scene in SCENES]


def event(entry):
    if entry == "right":
        return "Right"
    if not isinstance(entry, list) or len(entry) != 3:
        raise ValueError("expected access event")
    name, receiver, args = entry
    if name not in ("getter", "setter") or not isinstance(args, list):
        raise ValueError("expected getter or setter call")
    values = ", ".join(f"Boolean({bit(v)})" for v in args)
    return f"Invoke({1 if name == 'getter' else 2}, {bit(receiver)}, [{values}])"


def descriptor(cell):
    if cell is None:
        return "None"
    if not isinstance(cell, list) or len(cell) != 5:
        raise ValueError("expected property record")
    kind, a, b, e, c = cell
    x, y, enum, config = map(bit, (a, b, e, c))
    if kind == "data":
        return f"Some(DataProperty(Boolean({x}), {y}, {enum}, {config}))"
    if kind != "accessor":
        raise ValueError("unknown property kind")
    return f"Some(AccessorProperty({'Some(1)' if a else 'None'}, {'Some(2)' if b else 'None'}, {enum}, {config}))"


def decode(row):
    if not isinstance(row, list) or len(row) != 3 or not isinstance(row[1], list):
        raise ValueError("expected completion, event list and property")
    result, events, cell = row
    failures = {"null": "Null", "undefined": "Undefined", "TypeError": "Object(3)", "SyntaxError": "Object(4)"}
    if type(result) is bool:
        output = f"Ok(Boolean({bit(result)}))"
    elif isinstance(result, str) and result in failures:
        output = f"Err({failures[result]})"
    else:
        raise ValueError("unknown completion")
    return f"Sample::mk({output}, [{', '.join(map(event, events))}], {descriptor(cell)})"


def directive(name):
    # Validate all boundaries, including any reached after the prologue.
    body = [(p.text, p.bare()) for p in TEXT[name]]
    for text, bare in body:
        if not bare:
            break
        if text in (SINGLE, DOUBLE):
            return True
    return False


def predict(case):
    try:
        strict = directive(case.script)
        for kind, body in reversed(case.path):
            strict = directive(body) or kind == "class" or (strict and kind in ("direct", "closure", "arrow"))
        return strict
    except SyntaxError:
        return None


def proposal(case):
    mode = predict(case)
    scene = case.scene
    refused = scene in ("Locked", "LockOnRight", "ReadOnlyAccessor")
    value = "TypeError" if mode and refused else True
    events = ["right"]
    if mode is None:
        value, events = "SyntaxError", []
    elif scene == "FailRight":
        value = "undefined"
    elif scene in ("Setter", "FailSetter"):
        events.append(["setter", True, [True]])
        if scene == "FailSetter":
            value = "null"
    if scene in ("Locked", "Writable", "LockOnRight"):
        changed = mode is not None and scene == "Writable"
        writable = scene == "Writable" or (mode is None and scene == "LockOnRight")
        cell = ["data", changed, writable, False, False]
    else:
        cell = ["accessor", True, scene != "ReadOnlyAccessor", False, False]
    return [value, events, cell]


def prelude(inputs):
    # Parse each context once for all seven heap scenarios.
    seen = {}
    for case in inputs:
        name = case.name()
        if name in seen:
            if seen[name] != (case.script, case.path):
                raise ValueError("ambiguous source name")
            continue
        seen[name] = case.script, case.path
        mode = predict(case)
        value = "None" if mode is None else f"Some({bit(mode)})"
        yield f"    fn {name} → Source {{ {case.syntax()} }}"
        yield f"    theorem decide_{name}: decision({name}) = {value} {{ Refl() }}"


def certificate(case):
    return ["    { rw(predict, decide_" + case.name() + "); Refl() }"]


PROBE = Probe("directive_writes", "directive", "directive_context", "DirectiveProbe", "(caller: Strict::Code)",
              certificate=certificate, prelude=prelude)


def check(inputs, observations, replay):
    if inputs != cases() or not observations:
        raise ValueError("expected all directive cases and at least one engine")
    rows = {name: [decode(row) for row in samples] for name, samples in observations.items()}
    return compare(PROBE, inputs, rows, replay, predict=lambda case: decode(proposal(case)))
