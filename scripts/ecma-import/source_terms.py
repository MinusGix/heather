"""Concrete derivations using the same alternatives as the Heather printer.

Only the fragments listed here are used by the scope comparison.
Every program and its syntactic goal are checked by an equation.
"""
from dataclasses import dataclass
import json

from bound_model import apply
from parameter_cases import Identifier
import syntax_forms


@dataclass(frozen=True)
class Fragment:
    node: str
    tokens: tuple[str, ...]

    def __post_init__(self):
        if (self.node not in syntax_forms.leaves() or not isinstance(self.tokens, tuple) or not self.tokens
                or not all(isinstance(t, str) and t for t in self.tokens)):
            raise ValueError(f"expected tokens for a grammar fragment, got {self.node}")


@dataclass(frozen=True)
class Tree:
    tag: str
    args: tuple

    def __post_init__(self):
        form = syntax_forms.index().get(self.tag)
        if (not form or not isinstance(self.args, tuple) or not all(
                isinstance(a, (Tree, Fragment, Identifier)) for a in self.args)
                or tuple(a.node for a in self.args) != form.children):
            raise ValueError(f"wrong child types for {self.tag}")

    @property
    def form(self):
        return syntax_forms.index()[self.tag]

    @property
    def node(self):
        return self.form.alt.node

    @property
    def tokens(self):
        values = [(arg.source(),) if isinstance(arg, Identifier) else arg.tokens for arg in self.args]
        return self.form.render(values)


def make(tag, *args):
    return Tree(tag, args)


def name(word):
    return make("Id", Identifier(word))


def definitions(roots):
    """Share every subderivation, including certified identifier leaves."""
    names = {}
    lines = []

    def term(arg):
        if isinstance(arg, Fragment):
            return "⟨" + json.dumps(arg.tokens) + "⟩"
        if isinstance(arg, Identifier):
            source = json.dumps(arg.source())
            return f"IdentifierText::checked({source}, {arg.proposed_tree()}, Refl())"
        if arg not in names:
            args = [term(a) for a in arg.args]
            tag = f"part_{len(names)}"
            names[arg] = tag
            ty = syntax_forms.semantic(arg.node)
            expr = apply("Syntax::" + arg.form.name, args)
            lines.append(f"    fn {tag} → Syntax::Phrase<{ty}> {{ {expr} }}")
        return names[arg]

    for root in roots:
        term(root)
    return lines, names
