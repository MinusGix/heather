"""Generate the module folds over a single typed Module projection."""
import re

import bound_model
from bound_model import apply
import entry_grammar as g
import identifier_model
from entry_steps import OPTION, REQUEST, RESULT, definition, function, read
from parameter_model import indent, require
from source import DIRECTORY
from syntax_families import target

RULES = DIRECTORY / "module_text_rules.hthr"
OUTPUT = DIRECTORY / "module_text.hthr"
RESULTS = {**{op: f"List<{record}>" for op, record in g.ELEMENT.items()},
           "BoundNames": "List<String>", "StringValue": "String", "SV": "String", "PropName": "String|Empty",
           "ModuleRequestsEqual": "Boolean"}

# Every constructor carries the union of the children used by the
# folds and by the projection to BoundNames and scope queries.
TAGS = {
    "WithEntries": "OneAttribute MoreAttributes",
    "WithClause": "EmptyWith Attributes",
    "ImportedDefaultBinding": "DefaultBinding",
    "NameSpaceImport": "NamespaceBinding",
    "ImportSpecifier": "SameImport RenameImport",
    "ImportsList": "OneImport MoreImports",
    "NamedImports": "NoImports SomeImports CommaImports",
    "ImportClause": "DefaultOnly NamespaceOnly NamedOnly DefaultNamespace DefaultNamed",
    "ModuleExportName": identifier_model.LAYOUT["ModuleExportName"][1],
    "ExportSpecifier": "SameExport RenameExport",
    "ExportsList": "OneExport MoreExports",
    "NamedExports": "NoExports SomeExports CommaExports",
    "ExportFromClause": "Star NamespaceExport Chosen",
    "ImportDeclaration": "ImportFrom ImportWith SideEffect SideEffectWith",
    "ExportDeclaration": ("ExportFrom ExportWith ExportNamed ExportVar ExportDecl "
                          "DefaultFunction DefaultClass DefaultExpression"),
    "ModuleItem": "Import Export Local",
    "ModuleItemList": "OneItem MoreItems",
    "ModuleBody": "Items",
    "Module": "EmptyModule Nonempty",
}
TYPES = {
    "Module": "Program", "AttributeKey": "StaticKey::AttributeKey", "ModuleExportName": "Label",
    "IdentifierName": "Identifiers::IdentifierName", "StringLiteral": "JSString",
    "FromClause": "JSString", "ModuleSpecifier": "JSString",
    "StatementListItem": "Scope::Tree(Scope::Kind::StatementListItem)",
    **{n: "Names::" + n for n in ("ImportedBinding", "VariableStatement", "Declaration",
                                 "HoistableDeclaration", "ClassDeclaration")},
}


def site(alt, op):
    name = target(alt, op)
    if branch := g.EXPLICIT.get(name):
        return {"target": name, "rule": branch.target}
    child = g.delegate(alt, op)
    require(child, f"no rule for {name}")
    return {"target": name, "delegate": child}


def routes():
    for node in g.SHAPES:
        for alt in g.variants(node):
            yield alt, {op: site(alt, op) for op in g.OPS if node in g.DOMAIN[op]}


def fields(alt):
    children = [x for x in alt.children if x != "AssignmentExpression"]
    require(all(x in TYPES or x in g.SHAPES for x in children), f"unknown child of {alt.node}")
    return tuple(zip("xyz"[:len(children)], children, strict=True))


def constructors(node):
    return zip(g.variants(node), TAGS[node].split(), strict=True)


def data(node):
    lines = []
    for alt, tag in constructors(node):
        params = [f"{x}: {TYPES.get(n, n)}" for x, n in fields(alt)]
        lines.append(apply(tag, params) + ",")
    return "inductive " + TYPES.get(node, node) + " {\n" + indent("\n".join(lines)) + "\n}"


# Project to BoundNames by matching the two sets of constructors on
# their grammar coordinates, not by assuming the same field positions.
BINDING = {
    "ImportedDefaultBinding": "binding_default", "NameSpaceImport": "binding_namespace",
    "ImportSpecifier": "binding_specifier", "ImportsList": "binding_list", "NamedImports": "binding_named",
    "ImportClause": "binding_clause", "ImportDeclaration": "binding", "ExportDeclaration": "binding_export",
}


def projection(node):
    arms = []
    for (a, tag), (b, target_tag, kept) in zip(constructors(node), bound_model.constructors(node), strict=True):
        require((a.node, a.index, a.sub, a.rhs) == (b.node, b.index, b.sub, b.rhs),
                f"BoundNames grammar mismatch at {a.node}")
        require(len(set(kept.values())) == len(kept), f"reused binding child at {a.node}")
        ignored = {"FromClause", "WithClause", "ModuleSpecifier", "ExportFromClause", "NamedExports", "ModuleExportName"}
        require(all(n in kept.values() or n in ignored for _, n in fields(a)), f"discarded binding child at {a.node}")
        args = []
        for child in kept.values():
            matches = [x for x, n in fields(a) if n == child]
            require(len(matches) == 1, f"ambiguous or absent binding child {child} of {a.node}")
            x, = matches
            if child == node:
                args.append("prior")
            elif child in BINDING:
                args.append(apply(BINDING[child], [x]))
            else:
                require(TYPES.get(child) == "Names::" + child, f"incompatible binding child {child}")
                args.append(x)
        head = apply(tag, [x if n != node and n in kept.values() else "_" for x, n in fields(a)])
        if node in kept.values():
            head += " with (prior)"
        arms.append(f"{head} => {apply(target_tag, args)},")
    body = "match tree {\n" + indent("\n".join(arms)) + "\n}"
    return definition(BINDING[node], [("tree", node)], "Names::" + node, body)


def argument_type(op, node):
    if op == g.VIA_IMPORT or (op == g.VIA_EXPORT and node == "ExportFromClause"):
        return REQUEST
    if op == g.VIA_EXPORT:
        return OPTION


class Arm:
    def __init__(self, alt, op, branches):
        self.alt, self.op, self.branches = alt, op, branches
        self.children = fields(alt)

    def var(self, name, index=0):
        return [x for x, n in self.children if n == name][index]

    def invoke(self, index):
        x, node = self.children[index]
        if node == self.alt.node:
            return "prior"
        require(node in g.DOMAIN[self.op], f"wrong child for {self.op} of {self.alt.node}")
        args = [x + ".tree" if node == "ModuleExportName" else x]
        if self.op in g.ARGUMENT:
            wrap = argument_type(self.op, node) == OPTION and argument_type(self.op, self.alt.node) == REQUEST
            args.append("Some(request)" if wrap else "request")
        return apply(function(self.op, node), args)

    def argument(self, param):
        if param in ("first", "item", "items"):
            return self.invoke(0)
        if param == "rest":
            return self.invoke(-1)
        if param == "more":
            return self.invoke(1)
        if param == "leaf":
            (x, _), = self.children
            return x
        if param == "key":
            return f"StaticKey::attribute({self.var('AttributeKey')})"
        if param == "value":
            return self.var("StringLiteral")
        if param == "specifier":
            spec, = (x for x, n in self.children if n in g.SV)
            return spec
        if param == "attrs":
            return f"attributes_with_clause({self.var('WithClause')})"
        if param == "request":
            if self.op in g.ARGUMENT:
                return "request"
            branch = self.branches[site(self.alt, g.REQ)["rule"]]
            require(branch.singleton, "expected exactly one request for the declaration")
            return self.call(branch)
        if param == "via":
            x, node = self.children[0]
            op = g.VIA_IMPORT if self.op == g.IMP else g.VIA_EXPORT
            require(node in g.DOMAIN[op], f"expected {op} on {node}")
            return f"λ q => {function(op, node)}({x}, q)"
        if param == "own":
            return "Names::export_decl(binding_export(tree))"
        if param == "external_name":
            return f"external({self.var('ModuleExportName', -1)})"
        if param == "source":
            return f"external({self.var('ModuleExportName')})"
        if param == "name" and self.op == g.VIA_IMPORT:
            return f"local({self.var('ImportedBinding')})"
        if param == "name" and self.op == g.VIA_EXPORT:
            return f"external({self.var('ModuleExportName', -1)})"
        if param in ("name", "names"):
            (x, n), = self.children
            lookup = {"VariableStatement": "statement", "Declaration": "declaration",
                      "ClassDeclaration": "class_name", "HoistableDeclaration": "function_name"}
            return f"Names::{lookup[n]}({x})"
        raise ValueError(f"unaccounted operand {param} for {self.alt}")

    def call(self, branch):
        arguments = [self.argument(key) for key, _ in branch.params]
        return apply(branch.name.removeprefix("ModuleText::"), arguments)

    def result(self):
        dispatch = site(self.alt, self.op)
        if "delegate" in dispatch:
            return self.invoke(0)
        branch = self.branches[dispatch["rule"]]
        call = self.call(branch)
        return f"[{call}]" if branch.singleton else call

    def emit(self, tag):
        expr = self.result()
        names = [x if re.search(rf"\b{x}\b", expr) else "_" for x, _ in self.children]
        head = apply(tag, names)
        if self.alt.node in self.alt.children:
            require("prior" in expr, f"omitted recursion on {self.alt.node}")
            head += " with (prior)"
        line = f"{head} => {expr},"
        if len(line) + 12 > 120:
            line = head + " =>\n    " + expr + ","
        return line


def dispatcher(node, op, branches):
    receiver = "Identifiers::ModuleExportName" if node == "ModuleExportName" else TYPES.get(node, node)
    args = [("tree", receiver)]
    if ty := argument_type(op, node):
        args.append(("request", ty))
    arms = "\n".join(Arm(alt, op, branches).emit(tag) for alt, tag in constructors(node))
    return definition(function(op, node), args, RESULT[op], "match tree {\n" + indent(arms) + "\n}")


def functions(rules):
    branches = {}
    for rule in rules:
        branch, _ = read(rule)
        require(branch.alt.target not in branches, f"duplicate {branch.alt.target}")
        branches[branch.alt.target] = branch
    targets = {a.target for a in g.EXPLICIT.values()}
    require(branches.keys() == targets, "incomplete module SDOs")
    result = {}
    for node in g.SHAPES:
        # The leaf union is already generated by the identifier family.
        blocks = [] if node == "ModuleExportName" else [data(node)]
        if node in BINDING:
            blocks.append(projection(node))
        blocks.extend(dispatcher(node, op, branches) for op in g.OPS if node in g.DOMAIN[op])
        result[node] = indent("\n\n".join(blocks))
    return result


def dispatch(rules):
    return "namespace ModuleText {\n" + "\n\n".join(functions(rules).values()) + "\n}"
