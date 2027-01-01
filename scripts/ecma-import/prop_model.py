"""Project just the children needed by the static property-name rules."""
from dataclasses import dataclass
import re

from bound_grammar import Alternative
from bound_model import apply
from parameter_model import indent, require
import prop_grammar as g
from source import DIRECTORY

RULES = DIRECTORY / "static_key_rules.hthr"
OUTPUT = DIRECTORY / "static_keys.hthr"
RESULT = "Option<JSString>"
RESULTS = {g.OP: "String|Empty", "NumericValue": "Number|BigInt", "ToString": "String",
           "StringValue": "String", "SV": "String"}
# A CoverInitializedName has no PropName. It is only usable after
# refining the object cover in an assignment or parameter position.
TAGS = {
    "AttributeKey": "AttributeId AttributeString",
    "LiteralPropertyName": "LiteralId LiteralString LiteralNumber",
    "ComputedPropertyName": "Computed",
    "PropertyName": "LiteralName ComputedName",
    "ClassElementName": "PublicName PrivateName",
    "GeneratorMethod": "Generator",
    "AsyncMethod": "Async",
    "AsyncGeneratorMethod": "AsyncGenerator",
    "MethodDefinition": "PlainMethod YieldingMethod AwaitingMethod BothMethod Getter Setter",
    "FieldDefinition": "BareField InitializedField",
    "ClassElement": "Method StaticMethod Field StaticField StaticBlock Semicolon",
    "PropertyDefinition": "ShorthandProperty - Pair MethodProperty Spread",
}
LEAVES = {"IdentifierReference": "Shorthand", "IdentifierName": "Word", "StringLiteral": "JSString",
          "NumericLiteral": "Numeric"}
# These methods can reach a numeric property name.
FORMATTED = set(TAGS) - {"ComputedPropertyName", "AttributeKey"}
SOURCES = {"IdentifierReference": "StringValue", "IdentifierName": "StringValue", "StringLiteral": "SV",
           "NumericLiteral": "NumericValue", "PropertyName": g.OP, "ClassElementName": g.OP}


def function(node):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", node).lower()


def type_name(node):
    return LEAVES.get(node, "KeyNode" if node == "PropertyName" else node)


def arguments(source):
    if source is None:
        return []
    if source == "NumericLiteral":
        return ["n: Numeric", "digits: DecimalFormat"]
    return ["result: " + (RESULT if source in g.SHAPES else "JSString")]


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    source: str | None

    @property
    def name(self):
        a = self.alt
        return f"StaticKey::{function(a.node)}_{a.index}_{a.sub}"

    def emit(self):
        if not self.source:
            expr = "None"
        elif self.source == "NumericLiteral":
            expr = "Some(StaticKey::numeric(n).to_string(digits))"
        else:
            expr = "result" if self.source in g.SHAPES else "Some(result)"
        head = "fn " + apply(self.name, arguments(self.source)) + " → " + RESULT
        line = f"{head} {{ {expr} }}"
        return line if len(line) <= 120 else head + " {\n    " + expr + "\n}"


def child(alt):
    fields = [x for x in alt.children if x in g.SHAPES or x in LEAVES]
    require(len(fields) <= 1, f"ambiguous PropName input on {alt.target}")
    return fields[0] if fields else None


def read(rule):
    alts = g.GROUPS[rule.production]
    first = alts[0]
    source = child(first)
    require(all(child(a) == source for a in alts), "different inputs to a shared PropName step")
    after = {}
    if source == "NumericLiteral":
        start, end = rule.steps
        m = re.fullmatch(r"1\. Let (_[a-zA-Z]+_) be the NumericValue of \|NumericLiteral\|\.", start)
        require(m and end == f"1. Return ! ToString({m[1]}).", "expected conversion of the numeric literal")
        after = {1: {m[1]: "Number|BigInt"}}
    elif source:
        require(rule.steps == (f"1. Return the {SOURCES[source]} of |{source}|.",),
                f"expected the {source} child of {rule.production}")
    else:
        require(rule.steps == ("1. Return ~empty~.",), "expected no static property name")
    return Branch(first, source), after


def site(alt):
    if explicit := g.EXPLICIT.get(alt.target):
        return {"target": alt.target, "rule": explicit.target}
    if alt.rhs == "CoverInitializedName":
        return None
    require(len(alt.children) == 1 and alt.children[0] in g.SHAPES, f"missing rule for {alt.target}")
    return {"target": alt.target, "delegate": alt.children[0]}


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            yield alt, {g.OP: entry} if (entry := site(alt)) else {}


def inputs(source):
    if not source:
        return []
    if source in g.SHAPES:
        args = ["x", "digits"] if source in FORMATTED else ["x"]
        return [apply(function(source), args)]
    return {"NumericLiteral": ["x", "digits"], "StringLiteral": ["x"],
            "IdentifierReference": ["reference(x)"], "IdentifierName": ["spelling(x)"]}[source]


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt.target not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt.target] = branch
    require(branches.keys() == set(g.PRODUCTIONS[g.CLAUSE].values()), "incomplete PropName rules")
    result = {}
    for node in g.SHAPES:
        constructors, arms = [], []
        for alt, tag in zip(g.variants(node), TAGS[node].split(), strict=True):
            route = site(alt)
            if route is None:
                require(tag == "-", f"unexpected missing target {alt.target}")
                continue
            source = child(alt)
            constructors.append(apply(tag, [f"x: {type_name(source)}"] if source else []) + ",")
            pattern = apply(tag, ["x"] if source else [])
            args = inputs(source)
            if "rule" in route:
                expr = apply(branches[route["rule"]].name.removeprefix("StaticKey::"), args)
            else:
                expr, = args
            arms.append(f"{pattern} => {expr},")
        ty = type_name(node)
        decl = "inductive " + ty + " {\n" + indent("\n".join(constructors)) + "\n}"
        params = [f"tree: {ty}"] + (["digits: DecimalFormat"] if node in FORMATTED else [])
        head = "fn " + apply(function(node), params) + " → " + RESULT
        body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
        result[node] = indent(decl + "\n\n" + head + " {\n" + indent(body) + "\n}")
    return result


def dispatch(rules):
    return "namespace StaticKey {\n" + "\n\n".join(functions(rules).values()) + "\n}"
