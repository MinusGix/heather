"""Translate identifier steps to typed branches and grammar dispatch.

A branch consumes only its data dependencies. CodePointsToString computes
the units before packaging them with the separate String length proof.
"""
from dataclasses import dataclass
import re

import identifier_grammar as g
from parameter_model import indent, require
from source import DIRECTORY, PARAMETER

RULES = DIRECTORY / "identifier_rules.hthr"
OUTPUT = DIRECTORY / "identifiers.hthr"
# Method names and the parse constructors in grammar order. Identifier
# is the syntactic refinement excluding the ReservedWord production.
LAYOUT = {
    "UnicodeEscapeSequence": ("escape", "Four Braced"),
    "IdentifierStart": ("start", "Initial InitialEscape"),
    "IdentifierPart": ("part", "Continuation PartEscape"),
    "IdentifierName": ("points", "Begin Extend"),
    "Identifier": ("identifier", "AsIdentifier"),
    "IdentifierReference": ("reference", "RefId YieldRef AwaitRef"),
    "BindingIdentifier": ("binding", "BindId YieldBinding AwaitBinding"),
    "LabelIdentifier": ("label", "LabelId YieldLabel AwaitLabel"),
    "PrivateIdentifier": ("private_name", "Hash"),
    "ModuleExportName": ("export_name", "ExportId ExportString"),
}
# Typed leaves carry the result of matching a character, reading a
# bounded mathematical value, or applying SV to a StringLiteral.
LEAVES = {"IdentifierStartChar": "JSCodePoint", "IdentifierPartChar": "JSCodePoint",
          "Hex4Digits": "CodeUnit", "CodePoint": "JSCodePoint", "StringLiteral": "JSString"}
RESULT = {g.POINT: "JSCodePoint", g.POINTS: "List<JSCodePoint>", g.STRING: "List<CodeUnit>"}


def methods(node):
    if node == "IdentifierName":
        return (g.POINTS, g.STRING)
    return (g.POINT,) if node in ("IdentifierStart", "IdentifierPart", "UnicodeEscapeSequence") else (g.STRING,)


def function(node, op):
    require(op in methods(node), f"no {op} on {node}")
    if node == "IdentifierName" and op == g.STRING:
        return "units"
    return LAYOUT[node][0]


def children(alt):
    rhs = alt.rhs.removesuffix(" but not ReservedWord")
    return tuple(word for word in rhs.split() if not word.startswith("`"))


def apply(name, args):
    return name + "(" + ", ".join(args) + ")" if args else name


@dataclass(frozen=True)
class Branch:
    op: str
    alt: g.Alternative
    deps: tuple[tuple[str, str], ...]
    expression: str

    @property
    def name(self):
        return f"{function(self.alt.node, self.op)}_{self.alt.index}"

    def emit(self):
        params = []
        for i, (receiver, op) in enumerate(self.deps):
            ty = LEAVES[receiver] if receiver in LEAVES else RESULT[op]
            params.append(f"x{i}: {ty}")
        header = "fn Identifiers::" + apply(self.name, params) + " → " + RESULT[self.op]
        if len(header + self.expression) < 110:
            return header + " { " + self.expression + " }"
        return header + " {\n" + indent(self.expression) + "\n}"


def read(rule):
    op = g.METHOD[rule.clause]
    group = g.GROUPS[op][rule.production]
    deps, env, after = [], {}, {}
    result = None
    var = PARAMETER.pattern

    def value(child, method, derived=False):
        # A same-node call to the current operation needs the derived
        # child. StringValue invokes IdentifierCodePoints on the whole
        # IdentifierName, even when it also has an IdentifierName child.
        if method in g.OPS:
            require(child in LAYOUT and method in methods(child), f"invalid {method} target {child}")
        else:
            expected = {"Hex4Digits": "MV", "CodePoint": "MV", "StringLiteral": "SV",
                        "IdentifierStartChar": "matched", "IdentifierPartChar": "matched"}
            require(expected.get(child) == method, f"unexpected {method} target {child}")
        for alt in group:
            if child == alt.node and not derived:
                require(op == g.STRING and method == g.POINTS, "recursive call on the same node")
            else:
                require(derived == (child == alt.node) and children(alt).count(child) == 1, f"no such child {child}")
        require((child, method) not in deps, "duplicate identifier dependency")
        deps.append((child, method))
        return f"x{len(deps) - 1}"

    def invoke(expr, allowed):
        m = re.fullmatch(r"the ([A-Za-z]+) of (the derived )?\|([a-zA-Z0-9]+)\|", expr)
        require(m and m[1] in allowed, "expected typed identifier operation")
        return value(m[3], m[1], bool(m[2])), m[1]

    def local(name, expected):
        require(name in env and env[name][1] == expected, f"expected {expected} result {name}")
        return env[name][0]

    for i, step in enumerate(rule.steps, 1):
        require(result is None, "step after identifier return")
        if m := re.fullmatch(rf"1\. Let ({var}) be (.+)\.", step):
            require(m[1] not in env, "duplicate identifier binding")
            env[m[1]] = invoke(m[2], (g.POINT, g.POINTS))
            after[i] = {m[1]: "CodePoint" if env[m[1]][1] == g.POINT else "List<CodePoint>"}
            continue
        m = re.fullmatch(r"1\. Return (.+)\.", step)
        require(m, "expected identifier return")
        expr = m[1]
        if op == g.POINT:
            if m := re.fullmatch(r"the code point matched by \|([A-Za-z]+)\|", expr):
                result = value(m[1], "matched")
            else:
                m = re.fullmatch(r"the code point whose numeric value is the MV of \|([A-Za-z0-9]+)\|", expr)
                require(m, "expected a code point or bounded MV")
                arg = value(m[1], "MV")
                result = f"UTF16::point({arg})" if m[1] == "Hex4Digits" else arg
        elif op == g.POINTS:
            m = re.fullmatch(rf"(?:the list-concatenation of ({var}) and )?« ({var}) »", expr)
            require(m, "expected identifier point list")
            prefix = local(m[1], g.POINTS) + " ++ " if m[1] else ""
            result = prefix + "[" + local(m[2], g.POINT) + "]"
        elif m := re.fullmatch(rf"CodePointsToString\(({var})\)", expr):
            result = "UTF16::encode_all(" + local(m[1], g.POINTS) + ")"
        elif m := re.fullmatch(r'\*"(yield|await)"\*', expr):
            result = f'JSString::ascii("{m[1]}").value'
        else:
            prefix = "the string-concatenation of 0x0023 (NUMBER SIGN) and "
            result, called = invoke(expr.removeprefix(prefix), (g.STRING, "SV"))
            if called == "SV":
                result += ".value"
            if expr.startswith(prefix):
                result = "[CodeUnit::literal(0x0023), .." + result + "]"
    require(result is not None and all(f"x{i}" in result for i in range(len(deps))), "missing or unused identifier result")
    return Branch(op, group[0], tuple(deps), result), after


def alternatives(node):
    tags = LAYOUT[node][1].split()
    return zip(g.variants(node), tags, strict=True)


def datatype(node):
    arms = []
    for alt, tag in alternatives(node):
        fields = [f"a{i}: {LEAVES.get(child, child)}" for i, child in enumerate(children(alt))]
        arms.append(apply(tag, fields) + ",")
    return "inductive " + node + " {\n" + indent("\n".join(arms)) + "\n}"


def delegate(alt, op):
    args = children(alt)
    require(len(args) == 1 and args[0] in LAYOUT and op in methods(args[0]),
            f"expected a chain production for {alt.target(op)}")
    return args[0]


def routes():
    for node in LAYOUT:
        for alt, _ in alternatives(node):
            sites = {}
            for op in methods(node):
                target = alt.target(op)
                site = {"target": target}
                if target in g.EXPLICIT:
                    site["rule"] = g.EXPLICIT[target].target(op)
                else:
                    site["delegate"] = delegate(alt, op)
                sites[op] = site
            yield alt, sites


def render(node, op, branches):
    fn = function(node, op)
    head = f"fn {fn}(tree: {node}) → {RESULT[op]}"
    arms = []
    needs_children = False
    for alt, tag in alternatives(node):
        target = alt.target(op)
        actual = children(alt)
        if target in g.EXPLICIT:
            branch = branches[g.EXPLICIT[target].target(op)]
            name, deps = branch.name, branch.deps
        else:
            name, deps = None, ((delegate(alt, op), op),)
        args = []
        used = set()
        for child, method in deps:
            if child == node and method != op:
                args.append(function(node, method) + "(tree)")
                continue
            require(actual.count(child) == 1, f"ambiguous child in {target}")
            i = actual.index(child)
            used.add(i)
            needs_children = True
            x = f"a{i}"
            args.append(x if child in LEAVES else function(child, method) + "(" + x + ")")
        pattern = apply(tag, [f"a{i}" if i in used else "_" for i in range(len(actual))])
        arms.append((pattern, apply(name, args) if name else args[0]))
    if not needs_children and len({expr for _, expr in arms}) == 1:
        return head + " { " + arms[0][1] + " }"
    body = "match tree {\n" + indent("\n".join(f"{pat} => {expr}," for pat, expr in arms)) + "\n}"
    return head + " {\n" + indent(body) + "\n}"


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        key = branch.alt.target(branch.op)
        require(key not in branches, f"duplicate {key}")
        branches[key] = branch
    require(branches.keys() == {group[0].target(op) for op, group in g.groups()},
            "incomplete identifier operations")
    return {node: indent("\n\n".join(render(node, op, branches) for op in methods(node))) for node in LAYOUT}


def dispatch(rules):
    fns = functions(rules)
    parts = [part for node in LAYOUT for part in (indent(datatype(node)), fns[node])]
    return "namespace Identifiers {\n" + "\n\n".join(parts) + "\n}"
