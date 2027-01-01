"""Import, export and request projections of the same Module parse tree."""
from dataclasses import replace

import bound_grammar as bindings
import identifier_grammar as identifiers
import scope_grammar as scopes
import syntax_grammar

ATTR = "WithClauseToAttributes"
REQ = "ModuleRequests"
IMP, EXP = "ImportEntries", "ExportEntries"
VIA_IMPORT, VIA_EXPORT = IMP + "ForModule", EXP + "ForModule"
BINDINGS, NAMES = "ExportedBindings", "ExportedNames"
STRINGS = BINDINGS, NAMES
REFS = "ReferencedBindings"
OPS = ATTR, REQ, IMP, VIA_IMPORT, EXP, VIA_EXPORT, *STRINGS, REFS
METHOD = {("sec-" if op == ATTR else "sec-static-semantics-") + op.lower(): op for op in OPS}
RECORD = {ATTR: "ImportAttribute", REQ: "ModuleRequest", IMP: "ImportEntry", VIA_IMPORT: "ImportEntry",
          EXP: "ExportEntry", VIA_EXPORT: "ExportEntry"}
ELEMENT = {**RECORD, BINDINGS: "String", NAMES: "String", REFS: "Node"}
ARGUMENT = {VIA_IMPORT: "a ModuleRequest Record", VIA_EXPORT: "a ModuleRequest Record or *null*"}


def header(op):
    arg = f"_module_: {ARGUMENT[op]}, " if op in ARGUMENT else ""
    rows = {"String": "Strings", "Node": "Parse Nodes"}.get(ELEMENT[op], ELEMENT[op] + " Records")
    return f"Static Semantics: {op} ( {arg}): a List of {rows}"


HEADERS = {c: header(op) for c, op in METHOD.items()}
IMPORTS = ("ImportedDefaultBinding", "NameSpaceImport", "ImportSpecifier", "ImportsList", "NamedImports", "ImportClause")
EXPORTS = ("ExportSpecifier", "ExportsList", "NamedExports", "ExportFromClause")
TOP = ("ModuleItem", "ModuleItemList", "ModuleBody", "Module")
SHAPES = {
    "WithEntries": ("AttributeKey `:` StringLiteral", "AttributeKey `:` StringLiteral `,` WithEntries"),
    "WithClause": ("`with` `{` `}`", "`with` `{` WithEntries `,`? `}`"),
    **{n: bindings.SHAPES[n] for n in IMPORTS},
    "ModuleExportName": identifiers.SHAPES["ModuleExportName"],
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
          VIA_IMPORT: IMPORTS, VIA_EXPORT: EXPORTS,
          BINDINGS: (*EXPORTS[:-1], "ExportDeclaration", "ModuleItem", "ModuleItemList"),
          NAMES: (*EXPORTS, "ExportDeclaration", "ModuleItem", "ModuleItemList"),
          REFS: ("ModuleExportName", *EXPORTS[:-1])}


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


# Some one-child alternatives have their own algorithm instead
# of the implicit chain. The exceptions differ even for the same node.
EXPLICIT_CHAIN = {(ATTR, "WithClause"), (REQ, "ModuleItemList"), (BINDINGS, "ExportDeclaration"),
                  (NAMES, "ModuleItem"), (NAMES, "ExportFromClause")}


def groups(op):
    for node in DOMAIN[op]:
        blocks = {}
        for case, alt in cases(node, op):
            if delegate(alt, op) and (op, node) not in EXPLICIT_CHAIN:
                continue
            if node == "ModuleItem" and op == NAMES and alt.children == ("ExportDeclaration",):
                label = case
            elif node == "ModuleItem" or (node == "ExportDeclaration" and op == REQ and alt.index > 0):
                label = "empty"
            elif node == "ExportDeclaration" and op in STRINGS and alt.index >= 4:
                label = "default"
            else:
                label = case
            blocks.setdefault(label, {}).setdefault(case, []).append(alt)
        for block in blocks.values():
            yield node + " : " + " / ".join(block), tuple(a for group in block.values() for a in group)


GROUPS = {op: dict(groups(op)) for op in OPS}
PRODUCTIONS = {c: {key: group[0].target for key, group in GROUPS[op].items()} for c, op in METHOD.items()}
EXPLICIT = {a.target: group[0] for op in OPS for group in GROUPS[op].values() for a in group}
