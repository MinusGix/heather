"""Import, export and request projections of the same Module parse tree."""
from dataclasses import replace

import bound_grammar as bindings
import scope_grammar as scopes
import syntax_grammar

ATTR = "WithClauseToAttributes"
REQ = "ModuleRequests"
IMP, EXP = "ImportEntries", "ExportEntries"
VIA_IMPORT, VIA_EXPORT = IMP + "ForModule", EXP + "ForModule"
OPS = ATTR, REQ, IMP, VIA_IMPORT, EXP, VIA_EXPORT
METHOD = {("sec-" if op == ATTR else "sec-static-semantics-") + op.lower(): op for op in OPS}
RECORD = {ATTR: "ImportAttribute", REQ: "ModuleRequest", IMP: "ImportEntry", VIA_IMPORT: "ImportEntry",
          EXP: "ExportEntry", VIA_EXPORT: "ExportEntry"}
ARGUMENT = {VIA_IMPORT: "a ModuleRequest Record", VIA_EXPORT: "a ModuleRequest Record or *null*"}


def header(op):
    arg = f"_module_: {ARGUMENT[op]}, " if op in ARGUMENT else ""
    return f"Static Semantics: {op} ( {arg}): a List of {RECORD[op]} Records"


HEADERS = {c: header(op) for c, op in METHOD.items()}
IMPORTS = ("ImportedDefaultBinding", "NameSpaceImport", "ImportSpecifier", "ImportsList", "NamedImports", "ImportClause")
EXPORTS = ("ExportSpecifier", "ExportsList", "NamedExports", "ExportFromClause")
TOP = ("ModuleItem", "ModuleItemList", "ModuleBody", "Module")
SHAPES = {
    "WithEntries": ("AttributeKey `:` StringLiteral", "AttributeKey `:` StringLiteral `,` WithEntries"),
    "WithClause": ("`with` `{` `}`", "`with` `{` WithEntries `,`? `}`"),
    **{n: bindings.SHAPES[n] for n in IMPORTS},
    "ExportSpecifier": ("ModuleExportName", "ModuleExportName `as` ModuleExportName"),
    "ExportsList": bindings.series("ExportsList", "ExportSpecifier", ""),
    "NamedExports": ("`{` `}`", "`{` ExportsList `}`", "`{` ExportsList `,` `}`"),
    "ExportFromClause": ("`*`", "`*` `as` ModuleExportName", "NamedExports"),
    **{n: bindings.SHAPES[n] for n in ("ImportDeclaration", "ExportDeclaration")},
    **{n: scopes.SHAPES[n] for n in TOP},
}
# The implicit SV chains end at the literal supplied by the caller.
SV = {"FromClause": ("`from` ModuleSpecifier",), "ModuleSpecifier": ("StringLiteral",)}
DOMAIN = {ATTR: ("WithEntries", "WithClause"), REQ: ("ImportDeclaration", "ExportDeclaration", *TOP),
          IMP: ("ImportDeclaration", *TOP), EXP: ("ExportDeclaration", *TOP),
          VIA_IMPORT: IMPORTS, VIA_EXPORT: EXPORTS}


def definition(node):
    return node + " :"


def source(text, extended=False):
    shapes = SHAPES
    if extended:
        import bound_draft
        # The draft uses one optional comma for the last two productions.
        # Verify its expansions and retain the release indices in the model.
        named = ("`{` `}`", "`{` ExportsList `,`? `}`")
        if tuple(alt.rhs for _, alt in bindings.variants("NamedExports", named)) != SHAPES["NamedExports"]:
            raise ValueError("draft NamedExports alternatives differ")
        shapes = {**shapes, "NamedExports": named,
                  **{n: bound_draft.SHAPES[n] for n in ("NamedImports", "ExportDeclaration")}}
    return syntax_grammar.source(text, {**shapes, **SV}, definition)


def validate(grammar):
    look = bindings.LOOKAHEAD
    adjusted = tuple(s.replace(look, look.replace("∉ { ", "<! {").replace(" }]", "}]"))
                     for s in SHAPES["ExportDeclaration"])
    syntax_grammar.definitions(enumerate(grammar.splitlines(), 1),
                               {**SHAPES, **SV, "ExportDeclaration": adjusted}, definition)


def cases(node, op):
    if node == "WithClause":
        # Optional punctuation gives no extra ESMeta receiver.
        for i, rhs in enumerate(SHAPES[node]):
            yield rhs, bindings.Alternative(node, i, 0, rhs, op)
        return
    for case, alt in bindings.variants(node, SHAPES[node], op):
        if node == "Module":
            alt = replace(alt, rhs=alt.rhs or "[empty]")
            case = alt.rhs
        if op == REQ and node in ("ImportDeclaration", "ExportDeclaration"):
            case = alt.rhs
        yield case, alt


def variants(node):
    for _, alt in cases(node, ""):
        yield alt


def delegate(alt, op):
    if len(alt.children) == 1 and alt.children[0] in DOMAIN[op]:
        return alt.children[0]


def groups(op):
    for node in DOMAIN[op]:
        blocks = {}
        for case, alt in cases(node, op):
            if delegate(alt, op) and op != ATTR and not (op == REQ and node == "ModuleItemList"):
                continue
            if node == "ModuleItem" or (node == "ExportDeclaration" and op == REQ and alt.index > 0):
                label = "empty"
            else:
                label = case
            blocks.setdefault(label, {}).setdefault(case, []).append(alt)
        for block in blocks.values():
            yield node + " : " + " / ".join(block), tuple(a for group in block.values() for a in group)


GROUPS = {op: dict(groups(op)) for op in OPS}
PRODUCTIONS = {c: {key: group[0].target for key, group in GROUPS[op].items()} for c, op in METHOD.items()}
EXPLICIT = {a.target: group[0] for op in OPS for group in GROUPS[op].values() for a in group}
