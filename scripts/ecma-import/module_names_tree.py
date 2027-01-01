"""Independent ESMeta projection of both GetExportedNames methods."""
from module_schema import TEXT_NAMES, SYNTHETIC_NAMES
from structured import require
import tree_patterns as t

PROSE = [
    "We've reached the starting point of an `export *` circularity",
    "_module_ provides the direct binding for this export",
    "_module_ imports a specific binding for this export",
]
SEEN = "exportStarSet"
OUT = "exportedNames"
EMPTY = t.node("ListExpression", form=t.node("EmptyList", isNewUsed=True, typeDesc=None))
NULL = t.node("NullLiteral")
ENTRY = "an Export Entry Record"


def contains(base, item, negation=False):
    return t.node("ContainsCondition", list=t.read(base), negation=negation,
                  target=t.node("Expr", expr=item))


def append(var, expr):
    return t.node("AppendStep", elem=expr, ref=t.variable(var))


def explicit(slot, message):
    name = t.read("e", "ExportName")
    return t.for_each(ENTRY, "e", t.read("module", slot), t.prose(message, True),
                      t.assertion(t.pair(name, NULL, True)), append(OUT, name))


def stars():
    request, key = t.read("e", "ModuleRequest"), t.read("n")
    load = t.let("requestedModule", t.op("GetImportedModule", t.read("module"), request))
    nested = t.let("starNames", t.component_call("requestedModule", "GetExportedNames", t.read(SEEN)))
    test = t.pair(key, t.node("StringLiteral", s="default", form=t.node("SyntaxLiteral")), True)
    fresh = t.guard(contains(OUT, key, True), t.steps(append(OUT, key)))
    incoming = t.for_each(None, "n", t.read("starNames"), t.guard(test, t.steps(fresh)))
    return t.for_each(ENTRY, "e", t.read("module", "StarExportEntries"),
                      t.assertion(t.pair(request, NULL, True)), load, nested, incoming)


def text():
    status = t.assertion(t.pair(t.read("module", "Status"), t.node("EnumLiteral", name="new"), True))
    initial = t.guard(t.predicate(t.read(SEEN), "Present", True), t.assign(SEEN, EMPTY))
    skip = t.guard(contains(SEEN, t.read("module")), t.steps(t.prose(PROSE[0], True), t.returns(EMPTY)))
    return t.steps(status, initial, skip, append(SEEN, t.read("module")), t.let(OUT, EMPTY),
                   explicit("LocalExportEntries", PROSE[1]), explicit("IndirectExportEntries", PROSE[2]),
                   stars(), t.returns(t.read(OUT)))


def synthetic():
    note = "This implementation of GetExportedNames does not use _exportStarSet_."
    return t.steps(t.node("NoteStep", note=note), t.returns(t.read("module", "ExportNames")))


def witness(rule, body, prose):
    if rule.clause == SYNTHETIC_NAMES:
        require(not prose, "unexpected synthetic enumeration prose")
        t.project(body, synthetic())
        return """theorem synthetic_names_unchanged(xs: List<JSString>, seen: List<ℕ>):
    Module::synthetic_names(xs, seen) = Enumerated(xs, seen)
{ Refl() }"""
    require(rule.clause == TEXT_NAMES and prose == PROSE, "unexpected exported names prose")
    t.project(body, text())
    return """theorem named_before_stars(s: Module::Exports):
    Module::explicit_names(s) = s.locals.map(λ e => e.external) ++ s.indirect.map(λ e => e.external)
{ Refl() }

theorem name_visit(next: Module::Enumerator, s: Module::Source, id: ℕ, seen: List<ℕ>):
    Module::text_names(next, s, id, seen) =
        if seen.any(λ x => x == id) {
            Enumerated([], seen)
        } else {
            Module::collect_stars(next, s.loaded, s.exports.stars, seen ++ [id], Module::explicit_names(s.exports))
        }
{ Refl() }

theorem from_star(xs: List<JSString>, n: JSString):
    Module::inherit_name(xs, n) =
        if n == JSString::ascii("default") { xs }
        else { if xs.any(λ x => x == n) { xs } else { xs ++ [n] } }
{ Refl() }

theorem visit_star_names(xs, out: List<JSString>, n: JSString):
    Module::inherit_names([n, ..xs], out) = Module::inherit_names(xs, Module::inherit_name(out, n))
{ Refl() }

theorem star_exports(
    next: Module::Enumerator, rows: List<Module::Loaded>, r: Module::Request, rs: List<Module::Request>,
    seen, after: List<ℕ>, xs, out: List<JSString>, id: ℕ,
    lookup: Module::get_imported_module(rows, r) = Some(id), call: next(id, seen) = Enumerated(xs, after),
): Module::collect_stars(next, rows, [r, ..rs], seen, out) =
    Module::collect_stars(next, rows, rs, after, Module::inherit_names(xs, out))
{ rw(Module::collect_stars, lookup, call); Refl() }"""
