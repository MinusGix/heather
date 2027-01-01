"""Compile parameter-expression tests on the same trees as BoundNames.

Only the presence of a key expression or an initializer matters. No
evaluation or fabricated expression subtree is needed.
"""
from dataclasses import dataclass
import re

from bound_grammar import Alternative
import bound_model as names
import expression_grammar as g
from parameter_grammar import REFINED
from parameter_model import indent, require
from source import DIRECTORY, PARAMETER

RULES = DIRECTORY / "expression_rules.hthr"
OUTPUT = DIRECTORY / "expression_lists.hthr"


def function(node):
    return "computed" if node == g.PROPERTY else names.function(node)


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    deps: tuple[str, ...]
    value: str

    @property
    def name(self):
        return f"Expressions::{function(self.alt.node)}_{self.alt.index}_{self.alt.sub}"

    @property
    def arguments(self):
        return tuple(function(node) + "_test" for node in self.deps)

    @property
    def parameters(self):
        return [name + ": Bool" for name in self.arguments]

    def emit(self):
        header = names.apply("fn " + self.name, self.parameters) + " → Bool"
        if len(header) + len(self.value) < 110:
            return header + " { " + self.value + " }"
        return header + " {\n    " + self.value + "\n}"


def read(rule):
    op = g.METHOD[rule.clause]
    targets = g.GROUPS[op][rule.production]
    deps = []
    tests, covers, after = {}, {}, {}
    guard = result = None

    def child(node):
        require(all(t.children.count(node) == 1 for t in targets),
                f"missing or ambiguous child {node} in {rule.production}")
        return node

    def term(text):
        if text in ("*true*", "*false*"):
            return text[1:-1]
        if text in tests:
            return tests[text]
        m = re.fullmatch(rf"([A-Za-z]+) of (\|[A-Za-z]+\||{PARAMETER.pattern})", text)
        require(m, f"expected a parameter-expression test, got {text}")
        base = m[2]
        node = child(base[1:-1]) if base.startswith("|") else covers.get(base)
        require(g.DOMAIN.get(node) == m[1], f"invalid {m[1]} receiver {base}")
        if node not in deps:
            deps.append(node)
        return function(node) + "_test"

    for i, step in enumerate(rule.steps, 1):
        require(result is None, f"unreachable {op} step")
        if m := re.fullmatch(rf"1\. Let ({PARAMETER.pattern}) be (.+)\.", step):
            name, expr = m.groups()
            require(not guard and name not in tests and name not in covers, f"misplaced or repeated {name}")
            if cover := re.fullmatch(r"the \|([A-Za-z]+)\| that is covered by \|([A-Za-z]+)\|", expr):
                node, code = cover.groups()
                require(REFINED.get(child(code)) == node, f"incorrect {op} refinement")
                covers[name] = node
                after[i] = {name: node}
            else:
                tests[name] = term(expr)
                after[i] = {name: "Boolean"}
        elif m := re.fullmatch(r"1\. If (.+) is \*(true|false)\*, return (.+)\.", step):
            require(not guard, f"multiple {op} guards")
            test = term(m[1])
            guard = test if m[2] == "true" else "! " + test
            early = term(m[3])
        elif m := re.fullmatch(r"1\. Return (.+)\.", step):
            result = term(m[1])
        else:
            raise ValueError(f"unsupported {op} step {step}")
    require(result, f"missing {op} result")
    if guard:
        result = f"if {guard} {{ {early} }} else {{ {result} }}"
    return Branch(targets[0], tuple(deps), result), after


def site(alt):
    if first := g.EXPLICIT.get(alt.target):
        return {"target": alt.target, "rule": first.target}
    require(len(alt.children) == 1 and g.DOMAIN.get(alt.children[0]) == alt.method,
            f"no rule or chain for {alt.target}")
    return {"target": alt.target, "delegate": alt.children[0]}


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            yield alt, {alt.method: site(alt)} if node in g.DOMAIN else {}


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt.target not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt.target] = branch
    require(branches.keys() == {alt.target for alt in g.EXPLICIT.values()}, "incomplete parameter-expression tests")
    parts = {}
    for node in g.DOMAIN:
        arms = []
        for alt, (original, tag, fields) in zip(g.variants(node), names.constructors(node), strict=True):
            require(alt.rhs == original.rhs, f"different binding syntax for {node}")
            method = site(alt)
            rule = branches.get(method.get("rule"))
            deps = rule.deps if rule else (method["delegate"],)
            args = []
            for dep in deps:
                x, = (x for x, t in fields.items() if t == dep)
                args.append(f"{function(dep)}({x})")
            value = names.apply(rule.name.removeprefix("Expressions::"), args) if rule else args[0]
            pattern = names.apply(tag, [x if t in deps else "_" for x, t in fields.items()])
            arms.append(f"{pattern} => {value},")
        body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
        parts[node] = indent(f"fn {function(node)}(tree: Names::{node}) → Bool {{\n" + indent(body) + "\n}")
    return parts


def dispatch(rules):
    parts = functions(rules)
    # The mutually recursive pattern and list functions have to be
    # consecutive, with SingleNameBinding and PropertyName in scope.
    order = [g.PROPERTY, *(n for group in names.components() for n in group if n in parts)]
    require(set(order) == parts.keys(), "incomplete expression dispatch")
    return "namespace Expressions {\n" + "\n\n".join(parts[node] for node in order) + "\n}"
