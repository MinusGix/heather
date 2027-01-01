"""Render the binding and scope projections with concrete source.

Each rule emits its tokens in grammar order, including any inputs
discarded by the static semantics. Keep those open inputs explicit.
A cover uses its successfully refined alternative.
"""
from dataclasses import dataclass
from functools import cache
import json
import re

import bound_grammar
import bound_model as names
from parameter_grammar import REFINED
from parameter_model import indent, require
import scope_model as scope
from source import DIRECTORY
from syntax_families import target

OUTPUT = DIRECTORY / "syntax_forms.hthr"


def semantic(node):
    if node in names.LAYOUT or node in names.KEY_LAYOUT or node in bound_grammar.KEYWORDS:
        return f"Names::{node}"
    if node in scope.TAGS:
        return f"Scope::Tree(Scope::Kind::{node})"
    return None


@dataclass(frozen=True)
class Form:
    alt: bound_grammar.Alternative
    tag: str
    # Child symbols in source order, then the subset of child
    # positions contributing to the semantic projection.
    parts: tuple[str, ...]
    children: tuple[str, ...]
    keep: tuple[int, ...]

    @property
    def key(self):
        return target(self.alt, "Source")

    @property
    def name(self):
        return "make_" + scope.snake(self.tag)

    def render(self, values):
        """Splice in the tokens of each child. Empty expansions add no token."""
        tokens = []
        if len(values) != len(self.children):
            raise ValueError(f"wrong child count for {self.tag}")
        if any(not isinstance(v, tuple) or not all(isinstance(t, str) and t for t in v) for v in values):
            raise ValueError(f"expected token sequences for {self.tag}")
        pending = iter(values)
        for part in self.parts:
            if part.startswith("`"):
                tokens.append(part[1:-1])
            else:
                tokens.extend(next(pending))
        return tuple(tokens)

    def emit(self):
        args = []
        chunks = []
        inputs = []
        for part in self.parts:
            if part.startswith("`"):
                chunks.append("[" + json.dumps(part[1:-1]) + "]")
                continue
            arg = f"x{len(inputs)}"
            inputs.append(arg)
            ty = semantic(part)
            kind = f"Phrase<{ty}>" if ty else f"Fragment(Leaf::{part})"
            args.append(f"{arg}: {kind}")
            chunks.append(arg + ".tokens")
        ctor = "Names::" if self.alt.node in names.LAYOUT or self.alt.node in names.KEY_LAYOUT else "Scope::Tree::"
        term = names.apply(ctor + self.tag, [inputs[i] + ".tree" for i in self.keep])
        tokens = " ++ ".join(chunks) or "[]"
        result = "⟨" + term + ", " + tokens + "⟩"
        if self.tag == "Id":
            args = ["{ s: String }", "x: IdentifierText::Name(s)"]
            result = "identifier(x)"
        if self.alt.node == "LetOrConst":
            result = f"⟨{self.tag}, {tokens}⟩"
        ty = f"Phrase<{semantic(self.alt.node)}>"
        title = "fn " + names.apply(self.name, args) + " → " + ty
        if len(title) + 6 > 120:
            title = "fn " + self.name + "(\n" + indent(",\n".join(args)) + ",\n) → " + ty
        line = title + " { " + result + " }"
        if len(line) + 4 > 120:
            line = title + " {\n" + indent(result) + "\n}"
        return indent(line)


def read(alt, tag, fields):
    parts = () if alt.rhs == "[empty]" else tuple(alt.rhs.split())
    if alt.node in REFINED:
        require(alt.rhs == "MemberExpression Arguments", f"unexpected cover grammar for {tag}")
        parts = (REFINED[alt.node],)
    parts = tuple(REFINED.get(t, t) for t in parts)
    require(all(re.fullmatch(r"`[^`]+`|[A-Z][a-zA-Z0-9]*", word) for word in parts),
            f"unexpected spelling of {alt.rhs}")
    if tag == "Id":
        require(alt.node == "BindingIdentifier" and parts == ("Identifier",) and fields == ("Identifier",),
                "expected one Identifier token")
    children = tuple(w for w in parts if not w.startswith("`"))
    keep = tuple(i for i, node in enumerate(children) if node in fields)
    require(tuple(children[i] for i in keep) == tuple(fields), f"wrong retained children for {tag}")
    return Form(alt, tag, parts, children, keep)


def forms():
    for node in (*names.KEY_LAYOUT, *names.LAYOUT):
        for alt, tag, fields in names.constructors(node):
            yield read(alt, tag, tuple(fields.values()))
    for node in scope.TAGS:
        for alt, tag, refs in scope.constructors(node):
            yield read(alt, tag, tuple(ref.node for ref in refs))
    for i, (word, tag) in enumerate(zip(bound_grammar.KEYWORDS["LetOrConst"], ("Let", "Const"), strict=True)):
        yield read(bound_grammar.Alternative("LetOrConst", i, 0, word), tag, ())


@cache
def index():
    result = {}
    seen = set()
    for form in forms():
        if form.key in seen or form.name in seen or form.tag in result:
            raise ValueError(f"ambiguous syntax constructor {form.tag}")
        result[form.tag] = form
        seen.update((form.key, form.name))
    return result


def leaves():
    return sorted({x for f in index().values() for x in f.children if x != "Identifier" and not semantic(x)})


def functions():
    kinds = indent(indent(",\n".join(leaves()) + ","))
    statements = "\n\n".join(f.emit() for f in index().values())
    return f"""namespace Syntax {{
    inductive Leaf {{
{kinds}
    }}

    struct Fragment(k: Leaf) {{
        tokens: List<String>,
    }}

{statements}
}}"""


@cache
def lookup():
    return {form.key: form for form in index().values()}


def at(family, alt):
    # Only these grammar tables provide the actual inputs to the
    # printer. Other SDOs can project the same node differently.
    if family.key not in ("bindings", "scopes", "constants", "expressions"):
        return None
    form = lookup().get(target(alt, "Source"))
    require(form and form.alt.rhs == alt.rhs, f"inconsistent syntax projection of {alt}")
    return form


def fields(form):
    return {"target": form.key, "constructor": form.name, "children": list(form.children),
            "retained": list(form.keep)}
