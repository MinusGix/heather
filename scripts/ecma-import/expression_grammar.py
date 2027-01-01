"""Match ContainsExpression and IsComputedPropertyKey to the binding grammar.

Keep optional elisions together, but split the initializer cases. A
default on a binding pattern has an explicit result. Without the
initializer the same production delegates to the pattern.
"""
import bound_draft
import bound_grammar as names
import parameter_grammar as params
import syntax_grammar

KEY = "IsComputedPropertyKey"
HAS = "ContainsExpression"
OPS = (KEY, HAS)
METHOD = {"sec-static-semantics-" + op.lower(): op for op in OPS}
HEADERS = {c: f"Static Semantics: {op} ( ): a Boolean" for c, op in METHOD.items()}
PROPERTY = "PropertyName"
PATTERNS = (
    "BindingPattern", "ObjectBindingPattern", "ArrayBindingPattern", "BindingRestElement",
    "BindingPropertyList", "BindingElementList", "BindingElisionElement", "BindingProperty",
    "FunctionRestParameter",
)
DOMAIN = {PROPERTY: KEY, **{n: HAS for n in (*PATTERNS, *params.SHAPES) if n != params.COVER}}
# The two child productions of PropertyName supply only spelling.
SHAPES = {**names.PROPERTY, **{n: names.SHAPES[n] for n in DOMAIN if n != PROPERTY}}


def variants(node):
    for _, alt in names.variants(node, SHAPES[node], DOMAIN.get(node, "Source")):
        yield alt


def groups(op):
    for node, method in DOMAIN.items():
        if method != op:
            continue
        cases = {}
        for case, alt in names.variants(node, SHAPES[node], op):
            rhs = case if "Elision?" in case else alt.rhs
            cases.setdefault(rhs, []).append(alt)
        if node == "ObjectBindingPattern":
            first, second, *rest = cases
            cases = {first + " / " + second: cases[first] + cases[second], **{s: cases[s] for s in rest}}
        for rhs, targets in cases.items():
            # The spec explicitly delegates BindingRestElement to its
            # pattern, even though this also qualifies as a chain.
            if node != "BindingRestElement" and all(
                    len(t.children) == 1 and DOMAIN.get(t.children[0]) == op for t in targets):
                continue
            yield node + " : " + rhs, tuple(targets)


GROUPS = {op: dict(groups(op)) for op in OPS}
PRODUCTIONS = {c: {key: group[0].target for key, group in GROUPS[op].items()} for c, op in METHOD.items()}
EXPLICIT = {t.target: group[0] for groups_ in GROUPS.values() for group in groups_.values() for t in group}


def validate(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), SHAPES, names.definition)


def source(text, extended=False):
    shapes = SHAPES.copy()
    if extended:
        # bound_draft checks equality of the concrete alternatives
        # after the draft factors out the optional trailing comma.
        shapes["ObjectBindingPattern"] = bound_draft.SHAPES["ObjectBindingPattern"]
    return syntax_grammar.source(text, shapes, names.definition)
