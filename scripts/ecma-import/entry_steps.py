"""Read child calls, record fields and collection order before generating the folds."""
from dataclasses import dataclass
import re

from bound_grammar import Alternative
from bound_model import apply
import entry_grammar as g
from parameter_model import indent, require
from references import Reader
from source import PARAMETER

REQUEST = "Module::Request"
OPTION = "Option<Module::Request>"
STRING = "JSString"
TYPES = {"ModuleRequest": "Request", "ImportAttribute": "Attribute"}
RESULT = {op: f"List<Module::{TYPES.get(record, record)}>" for op, record in g.RECORD.items()}
RESULT.update({op: "List<JSString>" for op in g.STRINGS})
RESULT[g.REFS] = "List<Identifiers::ModuleExportName>"
PREFIX = {g.ATTR: "attributes", g.REQ: "requests", g.IMP: "imports", g.EXP: "exports",
          g.VIA_IMPORT: "imports", g.VIA_EXPORT: "exports",
          g.BINDINGS: "exported_bindings", g.NAMES: "exported_names", g.REFS: "referenced"}


def suffix(node):
    return "" if node == "Module" else "_" + re.sub(r"(?<!^)(?=[A-Z])", "_", node).lower()


def function(op, node):
    return PREFIX[op] + suffix(node)


def definition(name, params, result, body):
    args = [f"{var}: {ty}" for var, ty in params]
    head = "fn " + apply(name, args) + " → " + result
    if len(head) > 118:
        head = "fn " + name + "(\n" + indent(",\n".join(args)) + ",\n) → " + result
    line = head + " { " + body + " }"
    if "\n" not in line and len(line) <= 120:
        return line
    return head + " {\n" + indent(body) + "\n}"


@dataclass(frozen=True)
class Branch:
    alt: Alternative
    params: tuple[tuple[str, str], ...]
    expr: str
    # Lower an exactly singleton request list to its element, and
    # inject it into a list at the public ModuleRequests entry point.
    singleton: bool = False

    @property
    def name(self):
        a = self.alt
        return f"ModuleText::{function(a.method, a.node)}_{a.index}_{a.sub}"

    def emit(self):
        result = REQUEST if self.singleton else RESULT[self.alt.method]
        return definition(self.name, self.params, result, self.expr)


SORT = ("according to the lexicographic order of their [[Key]] field, treating the value of each such field as a "
        "sequence of UTF-16 code unit values. NOTE: This sorting is observable only in that hosts are prohibited "
        "from changing behaviour based on the order in which attributes are enumerated.")


def attribute(r, a):
    if a.node == "WithClause":
        if not a.children:
            return empty(r, a)
        attrs = r.bind("WithClauseToAttributes of |WithEntries|")
        r.expect(f"Sort {attrs} {SORT}")
        r.expect(f"Return {attrs}.")
        return Branch(a, (("items", RESULT[g.ATTR]),), "items.sort_by(ModuleText::attr_key)")
    key = r.bind("the PropName of |AttributeKey|")
    entry = r.bind("the ImportAttribute Record { [[Key]]: " + key + ", [[Value]]: the SV of |StringLiteral| }")
    params = (("key", STRING), ("value", STRING))
    if "WithEntries" in a.children:
        more = r.bind("WithClauseToAttributes of |WithEntries|")
        r.expect(f"Return the list-concatenation of « {entry} » and {more}.")
        return Branch(a, (*params, ("rest", RESULT[g.ATTR])), "[Module::Attribute::mk(key, value), ..rest]")
    r.expect(f"Return « {entry} ».")
    return Branch(a, params, "[Module::Attribute::mk(key, value)]")


def empty(r, a):
    r.expect("Return a new empty List.")
    return Branch(a, (), "[]")


def requests(r, a, after):
    if a.node == "ModuleItemList":
        if a.index == 0:
            r.expect("Return the ModuleRequests of |ModuleItem|.")
            return Branch(a, (("item", RESULT[g.REQ]),), "item")
        left = r.bind("the ModuleRequests of |ModuleItemList|")
        right = r.bind("the ModuleRequests of |ModuleItem|")
        item = r.bind_between("For each ModuleRequest Record ", f" of {right}, do")
        pattern = re.escape(f"If {left} does not contain a ModuleRequest Record ")
        pattern += "(" + PARAMETER.pattern + ")" + re.escape(f" such that ModuleRequestsEqual({item}, ")
        other, = r.match(pattern + r"\1\) is \*true\*, then", 1)
        require(other not in r.bound, "duplicate request binding")
        after[r.index - 1] = {item: "ModuleRequest", other: "ModuleRequest"}
        r.expect(f"Append {item} to {left}.", 2)
        r.expect(f"Return {left}.")
        # The first argument is the new request. Equality is directional
        # in the presence of duplicate attribute records.
        return Branch(a, (("first", RESULT[g.REQ]), ("more", RESULT[g.REQ])),
                      "more.foldl(λ xs q => if xs.any(λ p => Module::requests_equal(q, p)) { xs } else { xs ++ [q] }, first)")
    spec = next((n for n in a.children if n in g.SV), None)
    if not spec:
        return empty(r, a)
    s = r.bind(f"the SV of |{spec}|")
    params = (("specifier", STRING),)
    if "WithClause" in a.children:
        attrs = r.bind("WithClauseToAttributes of |WithClause|")
        params += (("attrs", RESULT[g.ATTR]),)
    else:
        attrs = "« »"
    r.expect("Return a List whose sole element is the ModuleRequest Record { [[Specifier]]: "
             + s + ", [[Attributes]]: " + attrs + " }.")
    fields = "specifier, attrs" if len(params) == 2 else "specifier, []"
    return Branch(a, params, f"Module::Request::mk({fields})", singleton=True)


def concat(r, a):
    suffix = " with argument " + r.names["_module_"] if a.method in g.ARGUMENT else ""
    x, y = (r.bind(f"the {a.method} of |{n}|{suffix}") for n in a.children)
    r.expect(f"Return the list-concatenation of {x} and {y}.")
    ty = RESULT[a.method]
    return Branch(a, (("first", ty), ("more", ty)), "first ++ more")


def imports(r, a, draft):
    if a.node == "NamedImports":
        return empty(r, a)
    if a.node in ("ImportClause", "ImportsList"):
        return concat(r, a)
    request = r.names["_module_"]
    params = (("request", REQUEST),)
    if "ModuleExportName" in a.children:
        origin = r.bind("the StringValue of |ModuleExportName|")
        local = r.bind("the StringValue of |ImportedBinding|")
        target = "NamedImport(source)"
        params += (("source", STRING),)
    elif a.node == "NameSpaceImport":
        local = r.bind("the StringValue of |ImportedBinding|")
        origin = "~namespace~" if draft else "~namespace-object~"
        target = "NamespaceImport"
    else:
        local = r.bind("the sole element of the BoundNames of |ImportedBinding|")
        default = a.node == "ImportedDefaultBinding"
        origin = '*"default"*' if default else local
        target = 'NamedImport(JSString::ascii("default"))' if default else "NamedImport(name)"
    entry = r.bind("the ImportEntry Record { [[ModuleRequest]]: " + request + ", [[ImportName]]: "
                   + origin + ", [[LocalName]]: " + local + " }")
    r.expect(f"Return « {entry} ».")
    return Branch(a, (*params, ("name", STRING)), f"[Module::ImportEntry::mk(request, {target}, name)]")


def record(request, origin, local, name):
    return ("ExportEntry Record { [[ModuleRequest]]: " + request + ", [[ImportName]]: " + origin
            + ", [[LocalName]]: " + local + ", [[ExportName]]: " + name + " }")


def pair(r, source, request):
    r.expect(f"If {request} is *null*, then")
    saved = r.bound.copy()
    local = r.bind(source, 1)
    origin = r.bind("*null*", 1)
    r.expect("Else,")
    r.bound = saved
    require(local == r.bind("*null*", 1) and origin == r.bind(source, 1), "inconsistent export branches")
    return local, origin


def exports(r, a, draft):
    request = r.names["_module_"]
    if a.node == "NamedExports":
        return empty(r, a)
    if a.node == "ExportsList":
        return concat(r, a)
    if a.node == "ExportFromClause":
        # The only caller dispatches this receiver with the sole
        # ModuleRequest. Null enters through NamedExports.
        params = (("request", REQUEST),)
        if a.index == 0:
            name, flag, expr = "*null*", "~all-but-default~", "[StarEntry(request)]"
        else:
            name = r.bind("the StringValue of |ModuleExportName|")
            flag = "~namespace~" if draft else "~all~"
            params += (("name", STRING),)
            expr = "[IndirectEntry(Module::ReExport::mk(name, request, NamespaceImport))]"
        entry = r.bind("the " + record(request, flag, "*null*", name))
        r.expect(f"Return « {entry} ».")
        return Branch(a, params, expr)
    params = (("request", OPTION), ("source", STRING))
    if a.index == 0:
        source = name = r.bind("the StringValue of |ModuleExportName|")
        external = "source"
    else:
        source = r.bind("the StringValue of the first |ModuleExportName|")
        name = r.bind("the StringValue of the second |ModuleExportName|")
        external = "name"
        params += (("name", STRING),)
    local, origin = pair(r, source, request)
    r.expect("Return a List whose sole element is a new " + record(request, origin, local, name) + ".")
    return Branch(a, params, f"""match request {{
    None => [LocalEntry(Module::LocalExport::mk({external}, source))],
    Some(q) => [IndirectEntry(Module::ReExport::mk({external}, q, NamedImport(source)))],
}}""")

def entries(r, a, after):
    if a.node == "ModuleItemList":
        return concat(r, a)
    if a.node in ("Module", "ModuleItem") or "ModuleSpecifier" in a.children:
        return empty(r, a)
    if "FromClause" in a.children:
        request = r.bind(f"the sole element of the ModuleRequests of |{a.node}|")
        after[r.index] = {request: "ModuleRequest"}
        target = a.children[0]
        r.expect(f"Return the {a.method}ForModule of |{target}| with argument {request}.")
        params = (("request", REQUEST), ("via", f"{REQUEST} → {RESULT[a.method]}"))
        return Branch(a, params, "via(request)")
    if "NamedExports" in a.children:
        r.expect("Return the ExportEntriesForModule of |NamedExports| with argument *null*.")
        return Branch(a, (("via", f"{OPTION} → {RESULT[g.EXP]}"),), "via(None)")
    node, = a.children
    if node in ("VariableStatement", "Declaration"):
        result = r.bind("a new empty List")
        names = r.bind(f"the BoundNames of |{node}|")
        name = r.bind_between("For each element ", f" of {names}, do")
        entry = record("*null*", "*null*", name, name)
        r.expect(f"Append the {entry} to {result}.", 1)
        r.expect(f"Return {result}.")
        return Branch(a, (("names", "List<JSString>"),), "names.map(λ x => LocalEntry(Module::LocalExport::mk(x, x)))")
    if node in ("HoistableDeclaration", "ClassDeclaration"):
        names = r.bind(f"the BoundNames of |{node}|")
        local = r.bind(f"the sole element of {names}")
        entry = record("*null*", "*null*", local, '*"default"*')
        r.expect("Return a List whose sole element is a new " + entry + ".")
        return Branch(a, (("name", STRING),), '[LocalEntry(Module::LocalExport::mk(JSString::ascii("default"), name))]')
    require(node == "AssignmentExpression", "unexpected export production")
    entry = r.bind("the " + record("*null*", "*null*", r'*"\*default\*"*', '*"default"*'))
    r.expect(f"Return « {entry} ».")
    return Branch(a, (), '[LocalEntry(Module::LocalExport::mk(JSString::ascii("default"), Names::marker))]')


def references(r, a):
    if a.node == "NamedExports":
        return empty(r, a)
    if a.node == "ExportsList":
        return concat(r, a)
    if a.node == "ExportSpecifier":
        r.expect("Return the ReferencedBindings of the first |ModuleExportName|.")
        return Branch(a, (("first", RESULT[g.REFS]),), "first")
    child, = a.children
    r.expect(f"Return a List whose sole element is the |{child}|.")
    if child == "IdentifierName":
        return Branch(a, (("leaf", "Identifiers::IdentifierName"),), "[ExportId(leaf)]")
    require(child == "StringLiteral", "expected a ModuleExportName leaf")
    return Branch(a, (("leaf", STRING),), "[ExportString(leaf)]")


def strings(r, a):
    op, node = a.method, a.node
    if node in ("ModuleItemList", "ExportsList"):
        return concat(r, a)
    if (node == "NamedExports" or (node == "ModuleItem" and a.index != 1)
            or (node == "ExportDeclaration" and a.index == 0 and op == g.BINDINGS)
            or (node == "ExportFromClause" and a.index == 0)):
        return empty(r, a)
    if node == "ExportSpecifier" or (node == "ExportFromClause" and a.index == 1):
        ordinal = ""
        param = "source"
        if a.children.count("ModuleExportName") == 2:
            ordinal = "the first " if op == g.BINDINGS else "the second "
        if op == g.NAMES:
            param = "external_name"
        r.expect(f"Return a List whose sole element is the StringValue of {ordinal}|ModuleExportName|.")
        return Branch(a, ((param, STRING),), f"[{param}]")
    if node == "ExportDeclaration":
        if a.index >= 4:
            if op == g.NAMES:
                r.expect('Return « *"default"* ».')
                return Branch(a, (), '[JSString::ascii("default")]')
            r.expect("Return the BoundNames of this |ExportDeclaration|.")
            return Branch(a, (("own", RESULT[op]),), "own")
        if a.index in (2, 3):
            child, = a.children
            r.expect(f"Return the BoundNames of |{child}|.")
            return Branch(a, (("names", RESULT[op]),), "names")
    child = a.children[0]
    require(child in g.DOMAIN[op], f"unsupported {a.target}")
    r.expect(f"Return the {op} of |{child}|.")
    return Branch(a, (("item", RESULT[op]),), "item")


def read(rule):
    r = Reader(rule)
    op = g.METHOD[rule.clause]
    a = g.GROUPS[op][rule.production][0]
    draft = rule.module_edition == "draft"
    after = {}
    if op == g.ATTR:
        result = attribute(r, a)
    elif op == g.REQ:
        result = requests(r, a, after)
    elif op == g.REFS:
        result = references(r, a)
    elif op in g.STRINGS:
        result = strings(r, a)
    elif op == g.VIA_IMPORT:
        result = imports(r, a, draft)
    elif op == g.VIA_EXPORT:
        result = exports(r, a, draft)
    else:
        result = entries(r, a, after)
    r.finish()
    return result, after
