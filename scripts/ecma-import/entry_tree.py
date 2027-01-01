"""Project ESMeta's module SDOs independently of the ecmarkup steps."""
from bound_model import apply
import entry_grammar as g
from entry_steps import SORT, read as branch
from parse_module_tree import NIL, NULL, record
from structured import require
from tree_patterns import TRUE, for_each, guard, let, node, op, pair, project, prose, read, returns, steps, syntax, variable

MODULE = read("module")
EMPTY = node("ListExpression", form=node("EmptyList", isNewUsed=True, typeDesc=None))
TEXT = {g.ATTR: "Import Attribute", g.REQ: "Module Request", g.IMP: "Import Entry",
        g.VIA_IMPORT: "Import Entry", g.EXP: "Export Entry", g.VIA_EXPORT: "Export Entry"}


def heading(a):
    params = []
    if a.method in (g.VIA_IMPORT, g.VIA_EXPORT):
        ty = "a Module Request Record" + (" or *null*" if a.method == g.VIA_EXPORT else "")
        params.append(node("Param", name="module", ty=ty, kind=node("Normal")))
    if a.method in g.STRINGS:
        rows = "Strings"
    elif a.method == g.REFS:
        rows = "Parse Nodes"
    else:
        rows = TEXT[a.method] + " Records"
    return node("SyntaxDirectedOperationHead",
                target=node("Target", lhsName=a.node, idx=a.index, subIdx=a.sub),
                methodName=a.method, isStatic=True, withParams=params, retTy=f"a List of {rows}")


def collect(found, name, head, obj):
    data = head.get("SyntaxDirectedOperationHead", {})
    if data.get("methodName") not in g.OPS:
        return
    require(name in g.EXPLICIT and name not in found, f"unexpected module SDO target {name}")
    first = g.EXPLICIT[name]
    alt, = (a for _, a in g.cases(first.node, first.method) if a.target == name)
    project(head, heading(alt))
    found[name] = obj


def literal(s):
    return node("StringLiteral", s=s, form=node("SyntaxLiteral"))


def single(x):
    return node("ListExpression", form=node("LiteralSyntax", entries=[x]))


def sole(x):
    return node("ListExpression", form=node("SoleElement", entry=x))


def concat(x, y):
    return node("ListConcatExpression", exprs=[x, y])


def call(name, child, *args):
    return syntax(child, name, *args, prefix=None if name == g.ATTR else "the")


def empty():
    return steps(returns(EMPTY)), "[]"


def attributes(a):
    if a.node == "WithClause":
        if a.index == 0:
            return empty()
        return steps(let("attributes", call(g.ATTR, "WithEntries")), prose("Sort _attributes_ " + SORT),
                     returns(read("attributes"))), "items.sort_by(ModuleText::attr_key)"
    entry = record("ImportAttribute Record", [("Key", read("key")), ("Value", call("SV", "StringLiteral"))], "the")
    start = let("key", call("PropName", "AttributeKey")), let("entry", entry)
    one = single(read("entry"))
    if a.index == 0:
        return steps(*start, returns(one)), "[Module::Attribute::mk(key, value)]"
    return (steps(*start, let("rest", call(g.ATTR, "WithEntries")), returns(concat(one, read("rest")))),
            "[Module::Attribute::mk(key, value)] ++ rest")


def requests(a):
    if a.node == "ModuleItemList":
        if a.index == 0:
            return steps(returns(call(g.REQ, "ModuleItem"))), "item"
        same = op("ModuleRequestsEqual", read("mr"), read("mr2"))
        exists = node("SuchThat", tyOpt="a Module Request Record", x=variable("mr2"), cond=pair(same, TRUE))
        test = node("ContainsCondition", list=read("requests"), negation=True, target=exists)
        append = node("AppendStep", elem=read("mr"), ref=variable("requests"))
        loop = for_each("a Module Request Record", "mr", read("additionalRequests"), guard(test, steps(append)))
        body = steps(let("requests", call(g.REQ, "ModuleItemList")),
                     let("additionalRequests", call(g.REQ, "ModuleItem")), loop, returns(read("requests")))
        return body, ("more.foldl(λ xs q => if xs.any(λ p => Module::requests_equal(q, p)) "
                      "{ xs } else { xs ++ [q] }, first)")
    if a.node not in ("ImportDeclaration", "ExportDeclaration") or (a.node == "ExportDeclaration" and a.index):
        return empty()
    base = "ModuleSpecifier" if a.index else "FromClause"
    prefix = [let("specifier", call("SV", base))]
    if a.sub:
        prefix.append(let("attributes", call(g.ATTR, "WithClause")))
    entry = record("ModuleRequest Record", [("Specifier", read("specifier")),
                                            ("Attributes", read("attributes") if a.sub else NIL)], "the")
    return steps(*prefix, returns(sole(entry))), "Module::Request::mk(specifier, " + ("attrs" if a.sub else "[]") + ")"


def join(a):
    args = [MODULE] if a.method in g.ARGUMENT else []
    left, right = a.children
    stem = "specs" if a.node in ("ImportsList", "ExportsList") else "entries"
    if a.method in (*g.STRINGS, g.REFS):
        stem = "names"
    x, y = stem + "1", stem + "2"
    return steps(let(x, call(a.method, left, *args)), let(y, call(a.method, right, *args)),
                 returns(concat(read(x), read(y)))), "first ++ more"

def imported(a):
    if a.node in ("ImportClause", "ImportsList"):
        return join(a)
    if a.node == "NamedImports":
        return empty()
    prefix = []
    name = "entry"
    if a.node == "NameSpaceImport":
        local = call("StringValue", "ImportedBinding")
        origin = node("EnumLiteral", name="namespace-object")
        term = "NamespaceImport"
    elif a.index == 1:
        prefix.append(let("importName", call("StringValue", "ModuleExportName")))
        local = call("StringValue", "ImportedBinding")
        origin = read("importName")
        term = "NamedImport(source)"
    else:
        local = node("SoleElementExpression", list=call("BoundNames", "ImportedBinding"))
        if a.node == "ImportedDefaultBinding":
            origin, term, name = literal("default"), 'NamedImport(JSString::ascii("default"))', "defaultEntry"
        else:
            origin, term = read("localName"), "NamedImport(name)"
    entry = record("ImportEntry Record", [("ModuleRequest", MODULE), ("ImportName", origin),
                                         ("LocalName", read("localName"))], "the")
    return (steps(*prefix, let("localName", local), let(name, entry), returns(single(read(name)))),
            f"[Module::ImportEntry::mk(request, {term}, name)]")


def export(request, origin, local, external, prefix="the"):
    return record("ExportEntry Record", [("ModuleRequest", request), ("ImportName", origin),
                                         ("LocalName", local), ("ExportName", external)], prefix)


def string_value(ordinal=None):
    expr = call("StringValue", "ModuleExportName")
    base = expr["InvokeSyntaxDirectedOperationExpression"]["base"]["NonterminalLiteral"]
    if ordinal:
        base.update(ordinal=ordinal, hasArticle=True)
    return expr


def exported(a):
    if a.node == "ExportsList":
        return join(a)
    if a.node == "NamedExports":
        return empty()
    if a.node == "ExportFromClause":
        if a.index == 0:
            star = export(MODULE, node("EnumLiteral", name="all-but-default"), NULL, NULL)
            return steps(let("entry", star), returns(single(read("entry")))), "[StarEntry(request)]"
        named = export(MODULE, node("EnumLiteral", name="all"), NULL, read("exportName"))
        return (steps(let("exportName", string_value()), let("entry", named), returns(single(read("entry")))),
                "[IndirectEntry(Module::ReExport::mk(name, request, NamespaceImport))]")
    source = read("sourceName")
    if a.index:
        prefix = [let("sourceName", string_value(1)), let("exportName", string_value(2))]
        external, term = read("exportName"), "name"
    else:
        prefix = [let("sourceName", string_value())]
        external, term = source, "source"
    select = guard(pair(MODULE, NULL),
                   steps(let("localName", source), let("importName", NULL)),
                   steps(let("localName", NULL), let("importName", source)))
    answer = export(MODULE, read("importName"), read("localName"), external, "a new")
    return (steps(*prefix, select, returns(sole(answer))),
            f"match request {{ None => [LocalEntry(Module::LocalExport::mk({term}, source))], "
            f"Some(q) => [IndirectEntry(Module::ReExport::mk({term}, q, NamedImport(source)))], }}")


def entries(a):
    if a.node == "ModuleItemList":
        return join(a)
    if a.node in ("Module", "ModuleItem") or (a.node == "ImportDeclaration" and a.index == 1):
        return empty()
    if a.index == 0:
        via, child = (g.VIA_IMPORT, "ImportClause") if a.method == g.IMP else (g.VIA_EXPORT, "ExportFromClause")
        req = node("SoleElementExpression", list=call(g.REQ, a.node))
        return steps(let("module", req), returns(call(via, child, MODULE))), "via(request)"
    if a.index == 1:
        return steps(returns(call(g.VIA_EXPORT, "NamedExports", NULL))), "via(None)"
    if a.index in (2, 3):
        entry = export(NULL, NULL, read("name"), read("name"))
        loop = for_each(None, "name", read("names"), node("AppendStep", elem=entry, ref=variable("entries")))
        return (steps(let("entries", EMPTY), let("names", call("BoundNames", a.children[0])), loop,
                      returns(read("entries"))), "names.map(λ k => LocalEntry(Module::LocalExport::mk(k, k)))")
    if a.index in (4, 5):
        named = export(NULL, NULL, read("localName"), literal("default"), "a new")
        return (steps(let("names", call("BoundNames", a.children[0])),
                      let("localName", node("SoleElementExpression", list=read("names"))), returns(sole(named))),
                '[LocalEntry(Module::LocalExport::mk(JSString::ascii("default"), name))]')
    default = export(NULL, NULL, literal("*default*"), literal("default"))
    return (steps(let("entry", default), returns(single(read("entry")))),
            '[LocalEntry(Module::LocalExport::mk(JSString::ascii("default"), JSString::ascii("*default*")))]')


def references(a):
    if a.node == "NamedExports":
        return empty()
    if a.node == "ExportsList":
        return join(a)
    if a.node == "ExportSpecifier":
        term = call(g.REFS, "ModuleExportName")
        term["InvokeSyntaxDirectedOperationExpression"]["base"]["NonterminalLiteral"].update(ordinal=1, hasArticle=True)
        return steps(returns(term)), "first"
    leaf = node("NonterminalLiteral", ordinal=None, name=a.children[0], flags=[], hasArticle=True)
    return steps(returns(sole(leaf))), "[ExportId(leaf)]" if a.index == 0 else "[ExportString(leaf)]"


def strings(a):
    is_name = a.method == g.NAMES
    if a.node in ("ExportsList", "ModuleItemList"):
        return join(a)
    if a.node == "ExportDeclaration":
        if a.index in (2, 3):
            return steps(returns(call("BoundNames", a.children[0]))), "names"
        if a.index >= 4:
            if is_name:
                return steps(returns(single(literal("default")))), '[JSString::ascii("default")]'
            bound = call("BoundNames", "ExportDeclaration")
            invoke = bound["InvokeSyntaxDirectedOperationExpression"]
            invoke["base"] = node("ThisParseNodeLiteral", desc=invoke["base"])
            return steps(returns(bound)), "own"
        if is_name or a.index == 1:
            return steps(returns(call(a.method, a.children[0]))), "item"
        return empty()
    if a.node == "ExportSpecifier":
        pos = (2 if is_name else 1) if a.index else None
        return steps(returns(sole(string_value(pos)))), "[external_name]" if is_name else "[source]"
    if a.node == "ExportFromClause" and a.index == 1:
        return steps(returns(sole(string_value()))), "[external_name]"
    if (a.node, a.index) in (("ExportFromClause", 2), ("ModuleItem", 1)):
        return steps(returns(call(a.method, a.children[0]))), "item"
    return empty()


def pattern(alt):
    reader = {g.ATTR: attributes, g.REQ: requests, g.IMP: entries, g.EXP: entries,
              g.VIA_IMPORT: imported, g.VIA_EXPORT: exported, g.BINDINGS: strings, g.NAMES: strings,
              g.REFS: references}
    return reader[alt.method](alt)


def witness(rule, alt, parsed, prose=()):
    sort = alt.method == g.ATTR and alt.node == "WithClause" and alt.index == 1
    require(tuple(prose) == (("Sort _attributes_ " + SORT,) if sort else ()), "unexpected module SDO prose")
    body, expected = pattern(alt)
    project(parsed["body"], body)
    decl, _ = branch(rule)
    params = apply("", [f"{v}: {ty}" for v, ty in decl.params])
    actual = apply(decl.name, [v for v, _ in decl.params])
    label = f"esmeta_{alt.method}_{alt.node}_{alt.index}_{alt.sub}"
    return f"// {alt.target}\ntheorem {label}{params}:\n    {actual} = {expected}\n{{ Refl() }}"
