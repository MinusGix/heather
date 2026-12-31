"""Read DeclarationPart on the same parse nodes as BoundNames."""
import bound_grammar as bindings
import syntax_grammar

OP = "DeclarationPart"
OPS = (OP,)
CLAUSE = "sec-static-semantics-declarationpart"
METHOD = {CLAUSE: OP}
HEADERS = {CLAUSE: f"Static Semantics: {OP} ( ): a Parse Node"}
SHAPES = {node: bindings.SHAPES[node] for node in ("HoistableDeclaration", "Declaration")}


def source(text):
    return syntax_grammar.source(text, SHAPES, bindings.definition)


def validate(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), SHAPES, bindings.definition)


def variants(node):
    for _, alt in bindings.variants(node, SHAPES[node], OP):
        yield alt


# A chain to another receiver inherits its definition.
GROUPS = {f"{node} : {a.rhs}": (a,) for node in SHAPES for a in variants(node) if a.rhs not in SHAPES}
PRODUCTIONS = {CLAUSE: {key: a.target for key, (a,) in GROUPS.items()}}
EXPLICIT = {a.target: a for a, in GROUPS.values()}
