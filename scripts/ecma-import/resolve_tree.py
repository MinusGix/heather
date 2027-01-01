"""Independent ESMeta projections for the two ResolveExport methods."""
from module_schema import RESOLVE, SYNTHETIC
from structured import require
import tree_patterns as t

PROSE = [
    "This is a circular import request",
    "_module_ provides the direct binding for this export",
    "_module_ does not provide the direct binding for this export",
    "_module_ imports a specific binding for this export",
    "A `default` export was not explicitly defined by this module",
    "There is more than one `*` export that includes the requested name",
]
NULL = t.node("NullLiteral")
AMBIGUOUS = t.node("EnumLiteral", name="ambiguous")
ENTRY = "an Export Entry Record"
EXPORT = t.read("exportName")
MATCH = t.pair(t.read("e", "ExportName"), EXPORT)


def binding(module, name):
    fields = [[t.field("Module"), t.read(module)], [t.field("BindingName"), name]]
    return t.returns(t.node("RecordExpression", tname="ResolvedBinding Record", fields=fields,
                            form=t.node("SyntaxLiteral", prefix=None)))


def synthetic():
    note = "This implementation of ResolveExport does not use _resolveSet_."
    absent = t.node("ContainsCondition", list=t.read("module", "ExportNames"), negation=True,
                    target=t.node("Expr", expr=EXPORT))
    return t.steps(t.node("NoteStep", note=note), t.guard(absent, t.returns(NULL)), binding("module", EXPORT))


def absent(label):
    return t.returns(t.Choice(label, ((NULL, "NoExport"), (AMBIGUOUS, "Ambiguous"))))


def revisited():
    same = t.compound(t.pair(t.read("module"), t.read("r", "Module")), "And", t.pair(EXPORT, t.read("r", "ExportName")))
    return t.for_each("a Record { [[Module]], [[ExportName]] }", "r", t.read("resolveSet"),
                      t.guard(same, t.steps(t.prose(PROSE[0], True), absent("cycle"))))


def remember():
    fields = [[t.field("Module"), t.read("module")], [t.field("ExportName"), EXPORT]]
    pair = t.node("RecordExpression", tname="Record", fields=fields, form=t.node("SyntaxLiteral", prefix="the"))
    return t.node("AppendStep", elem=pair, ref=t.variable("resolveSet"))


def local():
    name = t.Choice("key", ((t.read("e", "LocalName"), "local_name"), (t.read("e", "ExportName"), "external")))
    direct = t.steps(t.prose(PROSE[1], True), binding("module", name))
    return t.for_each(ENTRY, "e", t.read("module", "LocalExportEntries"), t.guard(MATCH, direct))


def loaded():
    request = t.read("e", "ModuleRequest")
    return t.assertion(t.pair(request, NULL, True)), t.let("importedModule", t.op("GetImportedModule", t.read("module"), request))


def resolve(expr):
    access = t.node("Access", base=t.variable("importedModule"), name="ResolveExport",
                    kind=t.node("Component", hasPostfix=False), form=t.node("Dot"))
    return t.node("InvokeMethodExpression", access=access, args=[expr, t.read("resolveSet")], tag=t.node("None"))


def type_assert(expr, ty):
    return t.assertion(t.node("TypeCheckCondition", expr=expr, negation=False, ty=[ty]))


def indirect():
    imported = t.read("e", "ImportName")
    ns = t.steps(t.prose(PROSE[2], True), binding("importedModule", t.node("EnumLiteral", name="namespace")))
    branch = t.steps(*loaded(), t.guard(t.pair(imported, t.node("EnumLiteral", name="all")), ns),
                     t.prose(PROSE[3], True), type_assert(imported, "a String"), t.returns(resolve(imported)))
    return t.for_each(ENTRY, "e", t.read("module", "IndirectExportEntries"), t.guard(MATCH, branch))


def stars():
    new, old = t.read("resolution"), t.read("starResolution")

    def different(slot):
        return t.pair(t.read("resolution", slot), t.read("starResolution", slot), True)

    conflicts = t.steps(t.prose(PROSE[5], True), t.guard(different("Module"), t.returns(AMBIGUOUS)),
                        t.guard(different("BindingName"), t.returns(AMBIGUOUS)))
    compare = t.guard(t.pair(old, NULL), t.steps(t.assign("starResolution", new)), conflicts)
    hit = t.steps(type_assert(new, "a Resolved Binding Record"), compare)
    return t.for_each(ENTRY, "e", t.read("module", "StarExportEntries"), *loaded(), t.let("resolution", resolve(EXPORT)),
                      t.guard(t.pair(new, AMBIGUOUS), t.returns(AMBIGUOUS)), t.guard(t.pair(new, NULL, True), hit))


def text():
    status = t.pair(t.read("module", "Status"), t.node("EnumLiteral", name="new"), True)
    empty = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
    fresh = t.guard(t.predicate(t.read("resolveSet"), "Present", True), t.assign("resolveSet", empty))
    default = t.pair(EXPORT, t.node("StringLiteral", s="default", form=t.node("SyntaxLiteral")))
    note = 'A `default` export cannot be provided by an `export * from "mod"` declaration.'
    stop = t.steps(t.prose(PROSE[4], True), absent("default"), t.node("NoteStep", note=note))
    return t.steps(t.assertion(status), fresh, revisited(), remember(), local(), indirect(), t.guard(default, stop),
                   t.let("starResolution", NULL), stars(), t.returns(t.read("starResolution")))


def witness(rule, body, prose):
    if rule.clause == SYNTHETIC:
        require(not prose, "unexpected synthetic export prose")
        t.project(body, synthetic())
        return """theorem synthetic_exports(names: List<JSString>, q: Module::Query, path: List<Module::Query>):
    Module::synthetic_resolve(names, q, path) =
        if names.any(λ n => n == q.name) {
            ResolvedExport(Success(Module::Resolved::mk(q.module_id, DirectName(q.name))), path)
        } else { ResolvedExport(NoExport, path) }
{ Refl() }"""
    require(rule.clause == RESOLVE and prose == PROSE, "unrecognized export resolution prose")
    plan = t.project(body, text())
    return f"""theorem export_path(
    next: Module::Resolver, s: Module::Source, q: Module::Query, path: List<Module::Query>,
): Module::text_resolve(next, s, q, path) =
    if path.any(λ x => q.module_id == x.module_id && q.name == x.name) {{
        ResolvedExport({plan["cycle"]}, path)
    }} else {{
        Module::search_entries(next, s, q, path ++ [q])
    }}
{{ Refl() }}

theorem local_target(
    next: Module::Resolver, s: Module::Source, q: Module::Query, path: List<Module::Query>,
    e: Module::LocalExport,
    selected: s.exports.locals.find_by(λ x => x.external, q.name) = Some(e),
): Module::search_entries(next, s, q, path) =
    ResolvedExport(Success(Module::Resolved::mk(q.module_id, DirectName(e.{plan["key"]}))), path)
{{ rw(Module::search_entries, selected); Refl() }}

theorem default_spelling: Module::default_name = JSString::ascii("default") {{ Refl() }}

theorem default_target(
    next: Module::Resolver, s: Module::Source, q: Module::Query, path: List<Module::Query>,
    local: s.exports.locals.find_by(λ x => x.external, q.name) = None,
    indirect: s.exports.indirect.find_by(λ x => x.external, q.name) = None,
    key: JSString.eq_bit(q.name, Module::default_name) = true,
): Module::search_entries(next, s, q, path) = ResolvedExport({plan["default"]}, path)
{{ rw(Module::search_entries, local, indirect, key); Refl() }}

theorem export_alias(
    next: Module::Resolver, xs: List<Module::Loaded>, e: Module::ReExport, path: List<Module::Query>,
    id: ℕ, found: Module::get_imported_module(xs, e.request) = Some(id),
): Module::follow_export(next, xs, e, path) =
    match e.import_name {{
        NamedImport(x) => next(Module::Query::mk(id, x), path),
        NamespaceImport => ResolvedExport(Success(Module::Resolved::mk(id, NamespaceName)), path),
    }}
{{ rw(Module::follow_export, found); Refl() }}

theorem export_conflict(a, b: Module::Resolved):
    Module::combine(Success(a), Success(b)) =
        if b.module_id == a.module_id && Module::same_binding_name(b.binding, a.binding) {{
            Success(a)
        }} else {{ Ambiguous }}
{{ Refl() }}

theorem star_pair(
    next: Module::Resolver, xs: List<Module::Loaded>, name: JSString, r: Module::Request, id: ℕ,
    path, after: List<Module::Query>, a: Module::Resolved, part: Module::Resolution,
    found: Module::get_imported_module(xs, r) = Some(id),
    call: next(Module::Query::mk(id, name), path) = ResolvedExport(part, after),
): Module::scan_stars(next, xs, name, [r], path, Success(a)) =
    ResolvedExport(Module::combine(Success(a), part), after)
{{
    rw(Module::scan_stars, found, call);
    match Module::combine(Success(a), part) {{
        _ => Refl(),
    }}
}}"""
