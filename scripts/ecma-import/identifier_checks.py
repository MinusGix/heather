"""Emit the tests on literal source characters and escaped code points."""
import identifier_characters as g
from identifier_model import LAYOUT
from parameter_model import indent
from source import DIRECTORY

OUTPUT = DIRECTORY / "identifier_checks.hthr"


def types():
    tags = "\n".join(f"        {name}," for name in g.delimiters())
    return "namespace Identifiers {\n    inductive Mark {\n" + tags + "\n    }\n}"


def shared(rules):
    values = {r.characters for r in rules if r.characters}
    if len(values) != 1:
        raise ValueError("missing or conflicting identifier character rules")
    return values.pop()


def predicate(rule, point, member):
    extra = [f"{point} == {n}" for n in rule.extras]
    return " || ".join([*extra, member])


def definitions(rules, prefix=""):
    out = {}

    def fn(name, args, body, ty="Bool"):
        out[name] = indent(f"fn {prefix}{name}({args}) → {ty} {{\n{indent(body)}\n}}")

    terminals = "\n".join(f"    {name} => {n}," for name, n in g.delimiters().items())
    fn("punctuation", "mark: Mark", "match mark {\n" + terminals + "\n}", "ℕ")
    for node, rule in zip(g.NODES, rules, strict=True):
        if node != rule.node:
            raise ValueError("misplaced identifier rule")
        initial = {"ID_Start": "true", "ID_Continue": "false"}[rule.prop]
        char = LAYOUT[node][0] + "_char"
        member = f"UnicodeID::member(UnicodeID::data, {initial}, c.value)"
        fn(char, "c: JSCodePoint", predicate(rule, "c.value", member))
    for rule in rules:
        base, tags = LAYOUT[rule.node]
        direct, escape = tags.split()
        fn(base + "_grammar", "tree: " + rule.node,
           f"match tree {{\n    {direct}(c) => {prefix}{base}_char(c),\n    {escape}(_) => true,\n}}")
        test = ("! " if rule.negative else "") + prefix + LAYOUT[rule.match][0] + "_char(escape(e))"
        fn(base + "_error", "tree: " + rule.node,
           f"match tree {{\n    {direct}(_) => false,\n    {escape}(e) => {test},\n}}")
    return out


def functions(rules, prefix=""):
    return "namespace Identifiers {\n" + "\n\n".join(definitions(rules, prefix).values()) + "\n}"


def comparison(rules):
    from proof_groups import compare_group

    source = next(r for r in rules if r.characters)
    return compare_group(source, functions(shared(rules), "candidate_"))
