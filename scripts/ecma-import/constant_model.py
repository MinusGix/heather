"""Translate declaration classification on the shared binding trees."""
from dataclasses import dataclass
import re

from bound_grammar import Alternative
import bound_model as names
import constant_grammar as g
from parameter_model import indent, require
from source import DIRECTORY

RULES = DIRECTORY / "constant_rules.hthr"
OUTPUT = DIRECTORY / "constant_declarations.hthr"


def function(node):
    return "keyword" if node == "LetOrConst" else names.function(node)


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    child: str | None
    value: str

    @property
    def name(self):
        return f"Constant::{function(self.alt.node)}_{self.alt.index}_{self.alt.sub}"

    def emit(self):
        inputs = "(is_constant: Bool)" if self.child else ""
        return f"fn {self.name}{inputs} → Bool {{ {self.value} }}"


def read(rule):
    alts = g.GROUPS[rule.production]
    require(len(rule.steps) == 1, f"expected a single result of {g.OP}")
    step, = rule.steps
    if m := re.fullmatch(r"1\. Return \*(true|false)\*\.", step):
        return Branch(alts[0], None, m[1]), {}
    if m := re.fullmatch(r"1\. Return IsConstantDeclaration of \|([a-zA-Z]+)\|\.", step):
        node = m[1]
        require(node in g.SHAPES and all(a.children.count(node) == 1 for a in alts),
                f"missing or ambiguous {g.OP} receiver {node}")
        return Branch(alts[0], node, "is_constant"), {}
    raise ValueError(f"unsupported {g.OP} step {step}")


def site(alt):
    if first := g.EXPLICIT.get(alt.target):
        return {"target": alt.target, "rule": first.target}
    if len(alt.children) == 1 and alt.children[0] in g.SHAPES:
        return {"target": alt.target, "delegate": alt.children[0]}
    require(alt.node == "ExportDeclaration" and (alt.index, alt.sub) in ((0, 1), (2, 0)),
            f"no rule or chain for {alt.target}")
    return None


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            method = site(alt)
            yield alt, {g.OP: method} if method else {}


def constructors(node):
    if node == "LetOrConst":
        for alt, tag in zip(g.variants(node), ("Let", "Const"), strict=True):
            yield alt, tag, {}
    else:
        for alt, (original, tag, fields) in zip(g.variants(node), names.constructors(node), strict=True):
            require(alt.rhs == original.rhs, f"different binding syntax for {alt.node}")
            yield alt, tag, fields


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt.target not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt.target] = branch
    require(branches.keys() == {a.target for a in g.EXPLICIT.values()}, f"incomplete {g.OP}")
    parts = {}
    for node in g.SHAPES:
        partial = node == "ExportDeclaration"
        arms = []
        for alt, tag, fields in constructors(node):
            method = site(alt)
            child, value = None, "None"
            if method:
                rule = branches[method["rule"]] if "rule" in method else None
                child = rule.child if rule else method["delegate"]
                if child:
                    x, = (x for x, t in fields.items() if t == child)
                    value = f"{function(child)}({x})"
                if rule:
                    value = names.apply(rule.name.removeprefix("Constant::"), [value] if child else [])
                if partial:
                    value = f"Some({value})"
            pattern = names.apply(tag, [x if t == child else "_" for x, t in fields.items()])
            arms.append(f"{pattern} => {value},")
        body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
        output = "Option<Bool>" if partial else "Bool"
        parts[node] = indent(f"fn {function(node)}(tree: Names::{node}) → {output} {{\n" + indent(body) + "\n}")
    return parts


def dispatch(rules):
    return "namespace Constant {\n" + "\n\n".join(functions(rules).values()) + "\n}"
