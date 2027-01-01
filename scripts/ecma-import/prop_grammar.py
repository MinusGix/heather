"""The defining grammar for PropName, including shared AttributeKey targets."""
import bound_grammar as bindings
import syntax_grammar

OP = "PropName"
OPS = (OP,)
CLAUSE = "sec-static-semantics-propname"
METHOD = {CLAUSE: OP}
HEADERS = {CLAUSE: f"Static Semantics: {OP} ( ): a String or ~empty~"}

YA = bindings.YA
ASYNC = "`async` " + bindings.NO_LINE
KEY = "ClassElementName" + YA
BODY = " `{` FunctionBody[~Yield, ~Await] `}`"
EXPR = "AssignmentExpression[+In, ?Yield, ?Await]"
SHAPES = {
    "AttributeKey": ("IdentifierName", "StringLiteral"),
    **bindings.PROPERTY,
    "ClassElementName": ("PropertyName" + YA, "PrivateIdentifier"),
    "GeneratorMethod": ("`*` " + KEY + " `(` UniqueFormalParameters[+Yield, ~Await] `)` `{` GeneratorBody `}`",),
    "AsyncMethod": (ASYNC + KEY + " `(` UniqueFormalParameters[~Yield, +Await] `)` `{` AsyncFunctionBody `}`",),
    "AsyncGeneratorMethod": (
        ASYNC + "`*` " + KEY + " `(` UniqueFormalParameters[+Yield, +Await] `)` `{` AsyncGeneratorBody `}`",
    ),
    "MethodDefinition": (
        KEY + " `(` UniqueFormalParameters[~Yield, ~Await] `)`" + BODY,
        "GeneratorMethod" + YA, "AsyncMethod" + YA, "AsyncGeneratorMethod" + YA,
        "`get` " + KEY + " `(` `)`" + BODY,
        "`set` " + KEY + " `(` PropertySetParameterList `)`" + BODY,
    ),
    "FieldDefinition": (KEY + " Initializer[+In, ?Yield, ?Await]?",),
    "ClassElement": ("MethodDefinition" + YA, "`static` MethodDefinition" + YA,
                     "FieldDefinition" + YA + " `;`", "`static` FieldDefinition" + YA + " `;`",
                     "ClassStaticBlock", "`;`"),
    "PropertyDefinition": ("IdentifierReference" + YA, "CoverInitializedName" + YA, "PropertyName" + YA + " `:` " + EXPR,
                           "MethodDefinition" + YA, "`...` " + EXPR),
}


def definition(node):
    return node + " :" if node == "AttributeKey" else bindings.definition(node)


def source(text):
    return syntax_grammar.source(text, SHAPES, definition)


def validate(grammar):
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1), SHAPES, definition)


def variants(node):
    for _, alt in bindings.variants(node, SHAPES[node], OP):
        yield alt


def groups():
    for node in SHAPES:
        if node == "AttributeKey":
            continue  # Both productions share the block for LiteralPropertyName.
        if node == "MethodDefinition":
            cases = tuple(a for a in variants(node) if a.index in (0, 4, 5))
            yield node + " : " + " / ".join(a.rhs for a in cases), cases
        elif node == "FieldDefinition":
            yield node + " : ClassElementName Initializer?", tuple(variants(node))
        else:
            for alt in variants(node):
                if (len(alt.children) == 1 and alt.children[0] in SHAPES) or alt.rhs == "CoverInitializedName":
                    continue
                key = f"{node} : {alt.rhs}"
                if node == "LiteralPropertyName" and alt.rhs != "NumericLiteral":
                    other, = (a for a in variants("AttributeKey") if a.rhs == alt.rhs)
                    yield f"{key} / AttributeKey : {alt.rhs}", (alt, other)
                else:
                    yield key, (alt,)


GROUPS = dict(groups())
PRODUCTIONS = {CLAUSE: {key: group[0].target for key, group in GROUPS.items()}}
EXPLICIT = {a.target: group[0] for group in GROUPS.values() for a in group}
