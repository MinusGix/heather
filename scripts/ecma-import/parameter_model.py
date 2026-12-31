"""Read parameter SDO steps and compile their calls as a fold of the syntax tree."""
from dataclasses import dataclass
import re

import parameter_grammar as g
from source import DIRECTORY, PARAMETER

RULES = DIRECTORY / "parameter_rules.hthr"
OUTPUT = DIRECTORY / "parameter_lists.hthr"
FIELD = {g.SIMPLE: "simple", g.HAS: "initialized", g.COUNT: "count"}
RESULT = {g.SIMPLE: "Bool", g.HAS: "Bool", g.COUNT: "ℕ"}
# Layout of the small attributes computed together for each subtree.
LAYOUT = {
    "Item": (g.SIMPLE, g.HAS),
    "Series": g.OPS,
    "Profile": (g.SIMPLE, g.COUNT),
    "Bool": (g.SIMPLE,),
}


@dataclass(frozen=True)
class Node:
    function: str
    input: str
    output: str
    patterns: tuple[str, ...] = ()


# Single-child wrappers preserve their child's representation. Parentheses
# supply the successfully refined subtree. Rest and all deeper pattern
# structure are irrelevant to the three operations.
NODES = {
    g.NAME: Node("single", "Name", "Item", ("PlainName", "DefaultName")),
    g.ELEMENT: Node("element", "Parameter", "Item", ("Named(child)", "PatternOnly", "DefaultPattern")),
    g.PARAM: Node("parameter", "Parameter", "Item"),
    g.LIST: Node("series", "Nonempty", "Series", ("First(last)", "More(_, last) with (prefix)")),
    g.FORMALS: Node("group", "Group", "Profile",
                    ("EmptyGroup", "RestOnly", "Regular(child)", "TrailingComma(child)", "WithRest(child)")),
    g.UNIQUE: Node("unique", "Group", "Profile"),
    g.SETTER: Node("setter", "Parameter", "Profile"),
    g.HEAD: Node("head", "Group", "Profile"),
    g.ARROW: Node("arrow", "Arrow", "Profile", ("Bare", "Parenthesized(child)")),
    g.ASYNC: Node("async_bare", "", "Profile"),
    g.ASYNC_HEAD: Node("async_head", "Group", "Bool"),
    g.COVER: Node("async_cover", "Group", "Bool"),
}


@dataclass(frozen=True)
class Dependency:
    node: str
    op: str

    @property
    def name(self):
        return NODES[self.node].function + "_" + FIELD[self.op]


@dataclass(frozen=True)
class Branch:
    op: str
    alt: g.Alternative
    deps: tuple[Dependency, ...]
    expression: str

    @property
    def name(self):
        node = NODES[self.alt.node].function
        return f"Parameters::{FIELD[self.op]}_{node}_{self.alt.index}_{self.alt.sub}"

    def emit(self):
        args = ", ".join(f"{x.name}: {RESULT[x.op]}" for x in self.deps)
        if args:
            args = f"({args})"
        header = f"fn {self.name}{args} → {RESULT[self.op]}"
        if len(header) > 110:
            header = f"fn {self.name}(\n    {args[1:-1]},\n) → {RESULT[self.op]}"
        if len(header + self.expression) < 110 and "\n" not in header:
            return header + " { " + self.expression + " }"
        return header + " {\n    " + self.expression + "\n}"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def call(node, op):
    require(node in NODES and op in LAYOUT[NODES[node].output], f"undefined {op} on {node}")
    return Dependency(node, op)


def read(rule):
    """Type-check every receiver in the current production or its refinement.
    In particular a covered head cannot be called directly on the cover.
    """
    op = g.METHOD[rule.clause]
    targets = g.GROUPS[op][rule.production]
    available = set.intersection(*(set(alt.children) for alt in targets))
    deps = []
    locals_ = {}
    after = {}
    guard = None
    early = None
    result = None

    def term(text, expected):
        if expected == "Bool" and text in ("*true*", "*false*"):
            return text[1:-1]
        if expected == "ℕ" and re.fullmatch(r"0|[1-9][0-9]*", text):
            return text
        if m := re.fullmatch(rf"({PARAMETER.pattern})(?: \+ (0|[1-9][0-9]*))?", text):
            kind, code = locals_.get(m[1], (None, None))
            require(kind == expected == "ℕ", f"unbound or non-numeric variable {m[1]}")
            return code if not m[2] else f"{code} + {m[2]}"
        m = re.fullmatch(rf"(the )?([A-Za-z]+) of (\|[A-Za-z]+\||{PARAMETER.pattern})", text)
        require(m and RESULT.get(m[2]) == expected and bool(m[1]) == (m[2] == g.COUNT),
                f"expected a {expected} term, got {text!r}")
        base = m[3]
        if base.startswith("|"):
            node = base[1:-1]
            require(node in available, f"no child {node} in {rule.production}")
        else:
            node = locals_.get(base, (None,))[0]
        dep = call(node, m[2])
        if dep not in deps:
            deps.append(dep)
        return dep.name

    def condition(text):
        parts = re.split(r" (or|and) ", text)
        require(len(parts) in (1, 3), f"unsupported condition {text}")
        terms = []
        for item in parts[::2]:
            m = re.fullmatch(r"(.+?) is \*(true|false)\*", item)
            require(m, f"expected a Boolean test, got {item}")
            terms.append(("" if m[2] == "true" else "! ") + term(m[1], "Bool"))
        return (" || " if parts[1:2] == ["or"] else " && ").join(terms)

    for i, step in enumerate(rule.steps, 1):
        require(step.startswith("1. ") and result is None, "expected a reachable top-level step")
        body = step[3:]
        if m := re.fullmatch(rf"Let ({PARAMETER.pattern}) be (.+)\.", body):
            name, expr = m.groups()
            require(guard is None and name not in locals_, f"misplaced or duplicate binding {name}")
            if cover := re.fullmatch(r"the \|([A-Za-z]+)\| that is covered by \|([A-Za-z]+)\|", expr):
                node, code = cover.groups()
                require((code in available or code == targets[0].node) and g.REFINED.get(code) == node,
                        "incorrect cover grammar refinement")
                locals_[name] = (node, None)
                after[i] = {name: node}
            else:
                locals_[name] = ("ℕ", term(expr, "ℕ"))
                after[i] = {name: "Index"}
        elif m := re.fullmatch(r"If (.+), return (.+)\.", body):
            require(guard is None, "unexpected second guard")
            guard = condition(m[1])
            early = term(m[2], RESULT[op])
        elif m := re.fullmatch(r"Return (.+)\.", body):
            result = term(m[1], RESULT[op])
        else:
            raise ValueError(f"unsupported parameter step {step!r}")
    require(result is not None, "missing final result")
    if guard:
        result = f"if {guard} {{ {early} }} else {{ {result} }}"
    return Branch(op, targets[0], tuple(deps), result), after


def resolve(branches, op, alt):
    """An explicit definition wins even if the production is also a chain."""
    target = g.EXPLICIT.get((op, alt))
    if target is None:
        require(len(alt.children) == 1, f"{alt.target(op)} has no definition or unique child")
        return None, [call(alt.children[0], op)]
    branch = branches.get((op, target))
    require(branch is not None, f"missing {target.target(op)}")
    return branch.name.removeprefix("Parameters::"), branch.deps


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        key = (branch.op, branch.alt)
        require(key not in branches, f"duplicate branch {key}")
        branches[key] = branch
    used = set()
    parts = {}
    for node, model in NODES.items():
        arms = []
        patterns = model.patterns or ("",)
        for alt, pattern in zip(g.variants(node), patterns, strict=True):
            bindings = {}

            def attribute(dep):
                if dep.node == node:
                    require(node == g.LIST and alt.index == 1, "non-structural recursion")
                    name = "prefix"
                else:
                    child = NODES[dep.node]
                    arg = "last" if node == g.LIST else "child"
                    name = bindings.setdefault(f"{child.function}({arg})", "part")
                    require(len(bindings) == 1, f"unexpected second subtree {alt.rhs}")
                return name if NODES[dep.node].output == "Bool" else f"{name}.{FIELD[dep.op]}"

            results = []
            for op in LAYOUT[model.output]:
                name, deps = resolve(branches, op, alt)
                args = ", ".join(attribute(d) for d in deps)
                if name:
                    used.add((op, g.EXPLICIT[op, alt]))
                results.append((name + (f"({args})" if args else "")) if name else args)
            value = ", ".join(results)
            if model.output != "Bool":
                if len(value) > 90:
                    value = "\n" + indent(",\n".join(results)) + ",\n"
                value = f"{model.output}::mk({value})"
            if bindings:
                source, var = next(iter(bindings.items()))
                value = f"let {var} := {source};\n{value}"
            if pattern:
                if bindings:
                    value = "{\n" + indent(value) + "\n}"
                arms.append(f"{pattern} => {value},")
            else:
                arms.append(value)
        args = f"(child: {model.input})" if model.input else ""
        code = f"fn {model.function}{args} → {model.output}"
        if model.patterns:
            expr = "match child {\n" + indent("\n".join(arms)) + "\n}"
        else:
            expr, = arms
        parts[node] = indent(code + " {\n" + indent(expr) + "\n}")
    require(used == branches.keys(), "unreachable parameter definition")
    return parts


def dispatch(rules):
    return "namespace Parameters {\n" + "\n\n".join(functions(rules).values()) + "\n}"


def indent(text):
    return "\n".join(("    " + line if line else "") for line in text.splitlines())


def routes():
    """One row per concrete grammar alternative, including chain defaults."""
    for node, layout in NODES.items():
        for alt in g.variants(node):
            sites = {}
            for op in LAYOUT[layout.output]:
                record = {"target": alt.target(op)}
                if main := g.EXPLICIT.get((op, alt)):
                    record["rule"] = main.target(op)
                else:
                    _, (dep,) = resolve({}, op, alt)
                    record["delegate"] = dep.node
                sites[op] = record
            yield alt, sites
