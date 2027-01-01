"""Generate token and syntax constructors for the module entry grammar.

The existing Source targets project binding and scope information.
ModuleSource keeps requests, references and external names as well.
Generate a Heather equality at every overlapping grammar coordinate.
"""
from dataclasses import replace
from functools import cache
import json

from bound_model import apply
import entry_grammar as g
import entry_model as model
from entry_steps import suffix
from parameter_model import indent, require
from source import DIRECTORY
from syntax_families import target
import syntax_forms as syntax

OUTPUT = DIRECTORY / "module_forms.hthr"
LAWS = DIRECTORY / "module_form_laws.hthr"
PROJECT = {**model.BINDING, "Module": "scope", "ModuleBody": "scope_body",
           "ModuleItemList": "scope_list", "ModuleItem": "scope_item"}
COMMA = "`,`?"
FROM = "FromClause"
SPECIFIER = "ModuleSpecifier"


def kind(node):
    if node == "AssignmentExpression":
        return "Syntax::Fragment(Syntax::Leaf::AssignmentExpression)"
    ty = "StaticKey::Word" if node == "IdentifierName" else model.TYPES.get(node, node)
    return f"Syntax::Phrase<{ty}>"


def header(decl, name, args, result=""):
    text = decl + " " + apply(name, args) + result
    if len(text) + (6 if result else 5) <= 120:
        return text
    params = ", ".join(args)
    if result or len(params) + 9 > 120:
        params = ",\n".join(args)
    return decl + " " + name + "(\n" + indent(params) + ",\n)" + result


def tokens(child, arg):
    # The two implicit SV chains consume a single StringLiteral.
    if child == FROM:
        return '(["from"] ++ ' + arg + ".tokens)"
    return arg + ".tokens"


class Form(syntax.Form):
    @property
    def key(self):
        return target(self.alt, "ModuleSource")

    @property
    def comma(self):
        return COMMA in self.parts

    def render(self, values, *, trailing=False):
        require(not trailing or self.comma, f"no optional comma on {self.tag}")
        parts = []
        for part in self.parts:
            if part == COMMA:
                if trailing:
                    parts.append("`,`")
            elif part == FROM:
                parts.extend(("`from`", part))
            else:
                parts.append(part)
        return syntax.Form.render(replace(self, parts=tuple(parts)), values)

    def args(self):
        args = [f"x{i}: {kind(n)}" for i, n in enumerate(self.children)]
        return args + (["trailing: Bool"] if self.comma else [])

    def emit(self):
        chunks = []
        children = iter(enumerate(self.children))
        for part in self.parts:
            if part == COMMA:
                chunks.append('(if trailing { [","] } else { [] })')
            elif part.startswith("`"):
                chunks.append("[" + json.dumps(part[1:-1]) + "]")
            else:
                i, child = next(children)
                chunks.append(tokens(child, f"x{i}"))
        tree = {"ExportId": "word", "ExportString": "quoted"}.get(self.tag, self.tag)
        value = apply(tree, [f"x{i}.tree" for i in self.keep])
        result = "⟨" + value + ", " + (" ++ ".join(chunks) or "[]") + "⟩"
        title = header("fn", self.name, self.args(), " → " + kind(self.alt.node))
        line = title + " { " + result + " }"
        if "\n" in title or len(line) + 4 > 120:
            line = title + " {\n" + indent(result) + "\n}"
        return indent(line)


@cache
def lookup():
    require(g.SV == {FROM: ("`from` ModuleSpecifier",), SPECIFIER: ("StringLiteral",)}, "unknown SV chain")
    forms, names = {}, set()
    for node in g.SHAPES:
        for alt, tag in model.constructors(node):
            fields = tuple(child for _, child in model.fields(alt))
            plain = alt
            if COMMA in alt.rhs:
                require(node == "WithClause" and alt.rhs.count(COMMA) == 1, "unexpected optional comma")
                plain = replace(alt, rhs=alt.rhs.replace(COMMA, "`,`"))
            base = syntax.read(plain, tag, fields)
            parts = tuple(alt.rhs.split()) if plain != alt else base.parts
            form = Form(alt, tag, parts, base.children, base.keep)
            require(form.key not in forms and form.name not in names, f"ambiguous module spelling {form.key}")
            forms[form.key] = form
            names.add(form.name)
    return forms


def at(alt):
    form = lookup().get(target(alt, "ModuleSource"))
    require(form and form.alt.rhs == alt.rhs, f"inconsistent module projection of {alt}")
    return form


def namespace(parts):
    return "namespace ModuleText::Concrete {\n" + "\n\n".join(parts) + "\n}"


def functions():
    return namespace(f.emit() for f in lookup().values())


def project(node):
    return "project" + suffix(node)


def projection(node):
    result = syntax.semantic(node)
    require(result, f"no scope or binding production for {node}")
    name = project(node)
    title = header("fn", name, [f"p: {kind(node)}"], f" → Syntax::Phrase<{result}>")
    return indent(title + " {\n    ⟨" + PROJECT[node] + "(p.tree), p.tokens⟩\n}")


def law(form):
    node = form.alt.node
    old = syntax.lookup().get(target(form.alt, "Source"))
    if node not in PROJECT:
        require(old is None, f"missing module projection for {node}")
        return None
    require(old and old.parts == form.parts and old.children == form.children and not form.comma,
            f"mismatched syntax constructors for {form.key}")
    args, reduced = [], []
    for i, child in enumerate(form.children):
        arg = f"x{i}"
        args.append(arg)
        if child in PROJECT:
            arg = apply(project(child), [arg])
        elif not syntax.semantic(child):
            arg = "⟨" + tokens(child, arg) + "⟩"
        reduced.append(arg)
    left = apply(project(node), [apply(form.name, args)])
    right = apply("Syntax::" + old.name, reduced)
    title = header("theorem", "same" + form.name.removeprefix("make"), form.args())
    return indent(title + ":\n" + indent(left + "\n= " + right) + "\n{\n    Refl()\n}")


def laws():
    parts = [projection(node) for node in PROJECT]
    parts.extend(block for f in lookup().values() if (block := law(f)))
    return namespace(parts)


def blocks(form):
    yield OUTPUT, form.emit()
    if proof := law(form):
        yield LAWS, proof


def fields(form):
    old = target(form.alt, "Source") if form.alt.node in PROJECT else None
    return {**syntax.fields(form), "projection": old, "optional_comma": form.comma,
            "literals": [i for i, n in enumerate(form.children) if n in (FROM, SPECIFIER, "StringLiteral")]}
