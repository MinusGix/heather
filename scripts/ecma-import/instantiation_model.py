"""Instantiate named and default-export declarations, including both generators."""
from dataclasses import dataclass
import re

import bound_model as names
import instantiation_grammar as g
from parameter_model import indent, require
from references import Reader
from source import DIRECTORY, PARAMETER

RULES = DIRECTORY / "instantiation_rules.hthr"
OUTPUT = DIRECTORY / "function_objects.hthr"

# The internal prototype of the function and the parent of its public
# prototype are distinct intrinsic objects, even for async generators.
KINDS = {
    "FunctionDeclaration": ("Function", "FunctionBody", None),
    "GeneratorDeclaration": ("GeneratorFunction", "GeneratorBody", "GeneratorPrototype"),
    "AsyncFunctionDeclaration": ("AsyncFunction", "AsyncFunctionBody", None),
    "AsyncGeneratorDeclaration": ("AsyncGeneratorFunction", "AsyncGeneratorBody", "AsyncGeneratorPrototype"),
}
INTRINSICS = {f"%{kind}.prototype%" for kind, _, _ in KINDS.values()}
INTRINSICS.update(f"%{p}%" for _, _, p in KINDS.values() if p)
RESULTS = {**dict.fromkeys(g.OPS, "PlainFunction"), "StringValue": "String",
           "OrdinaryFunctionCreate": "PlainFunction", "SetFunctionName": "Unused",
           "MakeConstructor": "Unused", "OrdinaryObjectCreate": "Object", "DefinePropertyOrThrow": "Unused"}
FLAGS = r"\*(true|false)\*"
DESCRIPTOR = (r"PropertyDescriptor \{ \[\[Value\]\]: (" + PARAMETER.pattern + r"), \[\[Writable\]\]: " + FLAGS
              + r", \[\[Enumerable\]\]: " + FLAGS + r", \[\[Configurable\]\]: " + FLAGS + r" \}")


def name(alt):
    suffix = "" if alt.method == g.CREATE else ("_named" if alt.index == 0 else "_default")
    return f"Instantiate::{names.function(alt.node)}{suffix}"


def header(caller, args):
    params = ["q: Instantiate::Inputs", *args]
    short = f"fn {caller}({', '.join(params)}) → Instantiate::Instance {{"
    if len(short) <= 120:
        return short + "\n"
    return f"fn {caller}(\n" + "".join(f"    {p},\n" for p in params) + ") → Instantiate::Instance {\n"


def cases(node, method):
    for alt, (base, tag, fields) in zip(g.variants(node, method), names.constructors(node), strict=True):
        require(alt.rhs == base.rhs and alt.index == base.index, f"wrong declaration shape for {node}")
        yield alt, tag, fields


@dataclass(frozen=True)
class Branch:
    alt: g.bindings.Alternative
    attributes: tuple = ()

    def emit(self):
        a = self.alt
        caller = name(a)
        if a.method == g.CREATE:
            arms = []
            for alt, tag, fields in cases(a.node, g.IMPLEMENT[a.node]):
                args = ", ".join(fields)
                arms.append(f"{tag}({args}) => {name(alt)}(q, {args}),")
            return (header(caller, [f"tree: Names::{a.node}"])
                    + "    match tree {\n" + indent(indent("\n".join(arms))) + "\n    }\n}")
        kind, _, parent = KINDS[a.node]
        ident = ["id: Names::BindingIdentifier"] if a.index == 0 else []
        label = "Names::spelling(id)" if ident else 'JSString::ascii("default")'
        # An anonymous declaration is possible only in an export default.
        outer = "q.site.outer" if ident else "ModuleCode"
        if parent:
            result = f"Instantiate::attach(q, f, {parent}, {', '.join(self.attributes)})"
        elif kind == "Function":
            result = "Instantiate::promote(q, f, ⟨Refl(), Refl(), Refl()⟩)"
        else:
            result = "Instantiate::Instance::mk(f, None)"
        return (header(caller, [*ident, "ps: Names::FormalParameters"])
                + f"    let args := Instantiate::request(q, {kind}Prototype, ps, {outer});\n"
                f"    let f := Instantiate::named(Closure::create(q.realm.runtime, args), {label});\n"
                f"    {result}\n}}")


def read(rule):
    op = g.METHOD[rule.clause]
    alt = g.GROUPS[op][rule.production][0]
    r = Reader(rule)
    env, private = r.names["_env_"], r.names["_privateEnv_"]
    if op == g.CREATE:
        method = g.IMPLEMENT[alt.node]
        r.expect(f"Return {method} of |{alt.node}| with arguments {env} and {private}.")
        r.finish()
        return Branch(alt), {}

    after = {}

    def bind(expr, ty):
        variable = r.bind(expr)
        after[r.index] = {variable: ty}
        return variable

    kind, body, parent = KINDS[alt.node]
    label = bind("the StringValue of |BindingIdentifier|", "String") if alt.index == 0 else '*"default"*'
    source = bind(f"the source text matched by |{alt.node}|", "List<CodePoint>")
    f = bind(f"OrdinaryFunctionCreate(%{kind}.prototype%, {source}, |FormalParameters|, |{body}|, "
             f"~non-lexical-this~, {env}, {private})", "PlainFunction")
    r.expect(f"Perform SetFunctionName({f}, {label}).")
    flags = ()
    if parent:
        prototype = bind(f"OrdinaryObjectCreate(%{parent}%)", "Object")
        start = f'Perform ! DefinePropertyOrThrow({f}, *"prototype"*, '
        value, writable, enumerable, configurable = r.match(re.escape(start) + DESCRIPTOR + r"\)\.")
        require(value == prototype, "expected a link to the newly allocated generator prototype")
        flags = writable, enumerable, configurable
    elif kind == "Function":
        r.expect(f"Perform MakeConstructor({f}).")
    r.expect(f"Return {f}.")
    r.finish()
    return Branch(alt, flags), after


def routes():
    for node in g.FUNCTIONS:
        for alt, body in zip(g.variants(node), g.variants(node, g.IMPLEMENT[node]), strict=True):
            yield alt, {a.method: {"target": a.target, "rule": g.EXPLICIT[a.target].target} for a in (alt, body)}
    for alt in g.variants(g.HOIST):
        child, = alt.children
        yield alt, {g.CREATE: {"target": alt.target, "delegate": child}}


def functions(rules):
    found = [read(rule)[0].alt.target for rule in rules]
    require(len(found) == len(set(found)) and set(found) == {a.target for a in g.EXPLICIT.values()},
            "incomplete function instantiation rules")
    # Each explicit rule already has its own source span. The dispatch
    # spans below locate the chain from HoistableDeclaration to it.
    arms = {}
    for alt, tag, fields in cases(g.HOIST, g.CREATE):
        child, = fields.values()
        require(alt.children == (child,), f"expected a single child of {tag}")
        target = name(next(g.variants(child)))
        arms[child] = f"        {tag}(x) => {target}(q, x),"
    arms[g.HOIST] = ("fn Instantiate::declare(q: Instantiate::Inputs, tree: Names::HoistableDeclaration) "
                     "→ Instantiate::Instance {\n    match tree {\n" + "\n".join(arms.values()) + "\n    }\n}")
    return arms


def dispatch(rules):
    return functions(rules)[g.HOIST]
