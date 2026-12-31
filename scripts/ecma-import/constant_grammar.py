"""Match IsConstantDeclaration to the declaration syntax shared with BoundNames."""
import bound_grammar as bindings
import syntax_grammar

OP = "IsConstantDeclaration"
OPS = (OP,)
CLAUSE = "sec-static-semantics-isconstantdeclaration"
METHOD = {CLAUSE: OP}
HEADERS = {CLAUSE: "Static Semantics: IsConstantDeclaration ( ): a Boolean"}

FUNCTIONS = ("FunctionDeclaration", "GeneratorDeclaration", "AsyncGeneratorDeclaration", "AsyncFunctionDeclaration")
SHAPES = {
    **bindings.KEYWORDS,
    **{n: bindings.SHAPES[n] for n in (*FUNCTIONS, "ClassDeclaration", "HoistableDeclaration", "LexicalDeclaration",
                                       "Declaration", "ExportDeclaration")},
}


def source(text):
    return syntax_grammar.source(text, SHAPES, bindings.definition)


def validate(grammar):
    # The complete BoundNames grammar includes the two keyword alternatives.
    bindings.validate(grammar)


def variants(node):
    for _, alt in bindings.variants(node, SHAPES[node], OP):
        yield alt


def group(alts):
    """Preserve the original multi-production blocks and their RHS order."""
    first, *others = alts
    words = [first.node + " : " + first.rhs]
    previous = first
    for alt in others:
        if alt.node != previous.node:
            words.append(alt.node + " :")
        words.append(alt.rhs)
        previous = alt
    return " / ".join(words), tuple(alts)


def groups():
    yield group(list(variants("LexicalDeclaration")))
    for keyword in variants("LetOrConst"):
        yield group([keyword])
    yield group([alt for node in FUNCTIONS for alt in variants(node)])
    yield group(list(variants("ClassDeclaration")))
    # The explicit export-from case has no WithClause. Do not extend it
    # to a different optional-child index or invent a VariableStatement SDO.
    yield group([a for a in variants("ExportDeclaration") if a.index in (0, 1, 6) and a.sub == 0])


GROUPS = dict(groups())
PRODUCTIONS = {CLAUSE: {key: alts[0].target for key, alts in GROUPS.items()}}
EXPLICIT = {a.target: alts[0] for alts in GROUPS.values() for a in alts}
