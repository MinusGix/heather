"""Independent tree projection for ParseModule including its initial record."""
import tree_patterns as t
from structured import require
from parse_module_model import NOTE


SEARCH = "Let _ie_ be the element of _importEntries_ whose [[LocalName]] is _ee_.[[LocalName]]."
NULL = t.node("NullLiteral")
BODY = t.read("body")
EMPTY = t.node("EnumLiteral", name="empty")
NIL = t.node("ListExpression", form=t.node("LiteralSyntax", entries=[]))


def record(kind, fields, prefix=None):
    return t.node("RecordExpression", tname=kind, fields=[[t.field(k), v] for k, v in fields],
                  form=t.node("SyntaxLiteral", prefix=prefix))


def new_module():
    return record("Source Text Module Record", [
        ("Realm", t.read("realm")), ("Environment", EMPTY), ("Namespace", EMPTY),
        ("CycleRoot", EMPTY), ("HasTLA", t.read("async")),
        ("AsyncEvaluationOrder", t.node("EnumLiteral", name="unset")), ("TopLevelCapability", EMPTY),
        ("AsyncParentModules", NIL), ("PendingAsyncDependencies", EMPTY), ("Status", t.node("EnumLiteral", name="new")),
        ("EvaluationError", EMPTY), ("HostDefined", t.read("hostDefined")), ("ECMAScriptCode", BODY),
        ("Context", EMPTY), ("ImportMeta", EMPTY), ("RequestedModules", t.read("requestedModules")),
        ("LoadedModules", NIL), ("ImportEntries", t.read("importEntries")),
        ("LocalExportEntries", t.read("localExportEntries")),
        ("IndirectExportEntries", t.read("indirectExportEntries")),
        ("StarExportEntries", t.read("starExportEntries")), ("DFSAncestorIndex", EMPTY),
    ])


def append(kind, expr):
    return t.node("AppendStep", elem=expr, ref=t.variable(kind + "ExportEntries"))


def indirect(name):
    return append("indirect", record("ExportEntry Record", [
        ("ModuleRequest", t.read("ie", "ModuleRequest")), ("ImportName", name),
        ("LocalName", NULL), ("ExportName", t.read("ee", "ExportName")),
    ], "the"))


def exports():
    local = append("local", t.read("ee"))
    ns = t.Choice("namespace", ((indirect(t.node("EnumLiteral", name="all")), "indirect"), (local, "local")))
    ns_steps = t.steps(t.node("NoteStep", note="This is a re-export of an imported module namespace object."), ns)
    direct = t.steps(t.node("NoteStep", note="This is a re-export of a single name."), indirect(t.read("ie", "ImportName")))
    ns_test = t.pair(t.read("ie", "ImportName"), t.node("EnumLiteral", name="namespace-object"))
    re_export = t.steps(t.node("NoteStep", note=NOTE.removeprefix("NOTE: ")), t.prose(SEARCH),
                        t.guard(ns_test, ns_steps, direct))
    missing = t.node("ContainsCondition", list=t.read("importedBoundNames"), negation=True,
                     target=t.node("Expr", expr=t.read("ee", "LocalName")))
    no_request = t.steps(t.guard(missing, t.steps(local), re_export))
    star_test = t.pair(t.read("ee", "ImportName"), t.node("EnumLiteral", name="all-but-default"))
    star = t.steps(t.assertion(t.pair(t.read("ee", "ExportName"), NULL)), append("star", t.read("ee")))
    request = t.guard(star_test, star, t.steps(append("indirect", t.read("ee"))))
    branch = t.guard(t.pair(t.read("ee", "ModuleRequest"), NULL), no_request, request, comma=False)
    return t.for_each("an Export Entry Record", "ee", t.read("exportEntries"), branch)


def syntax(name, *args):
    return t.node("InvokeSyntaxDirectedOperationExpression", base=BODY, name=name, args=list(args),
                  prefix=None if args else "the", tag=t.node("None"))


def tree():
    goal = t.node("NonterminalLiteral", ordinal=None, name="Module", flags=[], hasArticle=False)
    parse = t.let("body", t.op("ParseText", t.read("sourceText"), goal))
    bad = t.node("TypeCheckCondition", expr=BODY, negation=False, ty=["a List of Errors"])
    empty = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
    return t.steps(parse, t.guard(bad, t.returns(BODY)), t.let("requestedModules", syntax("ModuleRequests")),
                   t.let("importEntries", syntax("ImportEntries")),
                   t.let("importedBoundNames", t.op("ImportedLocalNames", t.read("importEntries"))),
                   t.let("indirectExportEntries", empty), t.let("localExportEntries", empty),
                   t.let("starExportEntries", empty), t.let("exportEntries", syntax("ExportEntries")), exports(),
                   t.let("async", syntax("Contains", t.node("CodeLiteral", code="await"))), t.returns(new_module()))


def witness(body, prose):
    require(prose == [SEARCH], "unexpected ParseModule import selection")
    decision = t.project(body, tree())["namespace"]
    namespace = ("LocalEntry(e)" if decision == "local" else
                 "IndirectEntry(Module::ReExport::mk(e.external, i.request, NamespaceImport))")
    return f"""theorem parse_through(e: Module::LocalExport, i: Module::ImportEntry):
    Module::re_export(e, i) = match i.import_name {{
        NamespaceImport => {namespace},
        NamedImport(name) => IndirectEntry(Module::ReExport::mk(e.external, i.request, NamedImport(name))),
    }}
{{ Refl() }}

theorem parse_empty(xs: List<Module::ImportEntry>): Module::partition(xs, []) = Module::Exports::mk([], [], [])
{{ Refl() }}

theorem parse_partition(xs: List<Module::ImportEntry>, e: Module::ExportEntry, es: List<Module::ExportEntry>):
    let tail := Module::partition(xs, es);
    Module::partition(xs, [e, ..es]) = match Module::prepare_entry(Module::re_export, xs, e) {{
        LocalEntry(l) => Module::Exports::mk([l, ..tail.locals], tail.indirect, tail.stars),
        IndirectEntry(i) => Module::Exports::mk(tail.locals, [i, ..tail.indirect], tail.stars),
        StarEntry(r) => Module::Exports::mk(tail.locals, tail.indirect, [r, ..tail.stars]),
    }}
{{ Refl() }}

theorem parse_local(xs: List<Module::ImportEntry>, e: Module::LocalExport):
    Module::prepare_entry(Module::re_export, xs, LocalEntry(e)) =
        match hit: Module::imported(xs, e.local_name) {{
            false => LocalEntry(e),
            true => Module::re_export(e, Module::lookup_import(xs, e.local_name, hit)),
        }}
{{ Refl() }}

theorem parse_module_record<B, E, R, H>(
    g: Module::Grammar<B, E>, text: List<JSCodePoint>, realm: R, host: H,
): Module::parse_module(g, text, realm, host) =
    match g.parse_text(text) {{
        Err(errors) => Err(errors),
        Ok(body) => Ok(Module::NewModule::mk(
            realm, EmptyField, EmptyField, EmptyField, g.contains_await(body), UnsetField, EmptyField, [],
            EmptyField, NewStatus, EmptyField, host, body, EmptyField, EmptyField, g.requests(body), [],
            g.imports(body), Module::partition(g.imports(body), g.exports(body)), None, EmptyField,
        )),
    }}
{{ Refl() }}"""
