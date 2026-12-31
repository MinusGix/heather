"""Translate projections of immediate children on the existing binding trees."""
from dataclasses import dataclass
import re

from bound_grammar import Alternative
import bound_model as names
from parameter_model import indent, require
import part_grammar as g
from source import DIRECTORY

RULES = DIRECTORY / "part_rules.hthr"
OUTPUT = DIRECTORY / "declaration_parts.hthr"

CASES = {
    "FunctionDeclaration": "Function", "GeneratorDeclaration": "Generator",
    "AsyncFunctionDeclaration": "Async", "AsyncGeneratorDeclaration": "AsyncGenerator",
    "ClassDeclaration": "Class", "LexicalDeclaration": "Lexical",
}


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    child: str

    @property
    def name(self):
        return f"Part::{names.function(self.alt.node)}_{self.alt.index}_{self.alt.sub}"

    def emit(self):
        return f"fn {self.name}(x: Names::{self.child}) → Part::Node {{ {CASES[self.child]}(x) }}"


def read(rule):
    alt, = g.GROUPS[rule.production]
    require(len(rule.steps) == 1, "expected one DeclarationPart step")
    step, = rule.steps
    m = re.fullmatch(r"1\. Return \|([a-zA-Z]+)\|\.", step)
    require(m and m[1] in CASES and alt.children == (m[1],), f"expected the child of {rule.production}")
    return Branch(alt, m[1]), {}


def site(alt):
    if alt.target in g.EXPLICIT:
        return {"target": alt.target, "rule": alt.target}
    require(len(alt.children) == 1 and alt.children[0] in g.SHAPES, f"missing rule for {alt.target}")
    return {"target": alt.target, "delegate": alt.children[0]}


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            yield alt, {g.OP: site(alt)}


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt.target not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt.target] = branch
    require(branches.keys() == g.EXPLICIT.keys(), "incomplete DeclarationPart")
    parts = {}
    for node in g.SHAPES:
        arms = []
        for alt, (original, tag, fields) in zip(g.variants(node), names.constructors(node), strict=True):
            require(alt.rhs == original.rhs and tuple(fields.values()) == alt.children,
                    "inconsistent binding projection")
            child, = fields
            route = site(alt)
            call = (branches[route["rule"]].name.removeprefix("Part::") if "rule" in route
                    else names.function(route["delegate"]))
            arms.append(f"{tag}({child}) => {call}({child}),")
        body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
        head = f"fn {names.function(node)}(tree: Names::{node}) → Node"
        parts[node] = indent(head + " {\n" + indent(body) + "\n}")
    return parts


def dispatch(rules):
    return "namespace Part {\n" + "\n\n".join(functions(rules).values()) + "\n}"
