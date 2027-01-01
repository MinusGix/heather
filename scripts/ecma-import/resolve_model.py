"""ResolveExport on source text and synthetic modules.

Loop variables are scoped to a single traversal. Record each guarded
call where its request and binding name have the required types.
"""
from contextlib import contextmanager
from dataclasses import dataclass
import re

from module_schema import RESOLVE, SYNTHETIC
from references import Reader


@dataclass(frozen=True)
class Plan:
    before: dict
    cycle: str
    default: str
    local: str
    earlier: bool


def absence(r, prefix, depth):
    case, = r.match(re.escape(prefix) + r"(\*null\*|~ambiguous~)\.", depth)
    return {"*null*": "NoExport", "~ambiguous~": "Ambiguous"}[case]


@contextmanager
def loop(r, kind, seq):
    outer = r.bound.copy()
    entry = r.bind_between("For each " + kind + " ", f" of {seq}, do")
    yield entry
    r.bound = outer


def cycle(r, m, name, seen):
    r.expect(f"Assert: {m}.[[Status]] is not ~new~.")
    r.expect(f"If {seen} is not present, set {seen} to a new empty List.")
    with loop(r, "Record { [[Module]], [[ExportName]] }", seen) as pair:
        r.expect(f"If {m} and {pair}.[[Module]] are the same Module Record and {name} is {pair}.[[ExportName]], then", 1)
        r.expect("Assert: This is a circular import request.", 2)
        result = absence(r, "Return ", 2)
    r.expect(f"Append the Record {{ [[Module]]: {m}, [[ExportName]]: {name} }} to {seen}.")
    return result


def local(r, m, name):
    with loop(r, "ExportEntry Record", f"{m}.[[LocalExportEntries]]") as e:
        r.expect(f"If {e}.[[ExportName]] is {name}, then", 1)
        r.expect(f"Assert: {m} provides the direct binding for this export.", 2)
        slot, = r.match(re.escape(f"Return ResolvedBinding Record {{ [[Module]]: {m}, [[BindingName]]: {e}.")
                        + r"\[\[(LocalName|ExportName)\]\] \}\.", 2)
        return {"LocalName": "local_name", "ExportName": "external"}[slot]


def imported(r, before, m, entry, depth):
    r.expect(f"Assert: {entry}.[[ModuleRequest]] is not *null*.", depth)
    target = r.bind(f"GetImportedModule({m}, {entry}.[[ModuleRequest]])", depth)
    before[r.index] = {entry: "RequestedExport"}
    return target


def indirect(r, before, m, name, seen, edition):
    with loop(r, "ExportEntry Record", f"{m}.[[IndirectExportEntries]]") as e:
        r.expect(f"If {e}.[[ExportName]] is {name}, then", 1)
        target = imported(r, before, m, e, 2)
        namespace = "~namespace~" if edition == "draft" else "~all~"
        r.expect(f"If {e}.[[ImportName]] is {namespace}, then", 2)
        r.expect(f"Assert: {m} does not provide the direct binding for this export.", 3)
        r.expect(f"Return ResolvedBinding Record {{ [[Module]]: {target}, [[BindingName]]: ~namespace~ }}.", 3)
        depth = 2
        if edition == "earlier":
            r.expect("Else,", 2)
            depth += 1
        r.expect(f"Assert: {m} imports a specific binding for this export.", depth)
        r.expect(f"Assert: {e}.[[ImportName]] is a String.", depth)
        r.expect(f"Return {target}.ResolveExport({e}.[[ImportName]], {seen}).", depth)
        before[r.index] = {target: "Module", e: "NamedReExport"}


def collision(r, current, previous, earlier):
    if earlier:
        r.expect("Else,", 2)
        r.expect("Assert: There is more than one `*` import that includes the requested name.", 3)
    else:
        r.expect('[id="step-resolveexport-conflict"] Else,', 2)
        r.expect("Assert: There is more than one `*` export that includes the requested name.", 3)
    r.expect(f"If {current}.[[Module]] and {previous}.[[Module]] are not the same Module Record, return ~ambiguous~.", 3)
    x, y = current + ".[[BindingName]]", previous + ".[[BindingName]]"
    if earlier:
        r.expect(f"If {x} is not {y} and either {x} or {y} is ~namespace~, return ~ambiguous~.", 3)
        r.expect(f"If {x} is a String, {y} is a String, and {x} is not {y}, return ~ambiguous~.", 3)
    else:
        r.expect(f"If {x} is not {y}, return ~ambiguous~.", 3)


def stars(r, before, m, name, seen, earlier):
    r.expect(f'If {name} is *"default"*, then')
    r.expect("Assert: A `default` export was not explicitly defined by this module.", 1)
    fallback = absence(r, "Return ", 1)
    r.expect('NOTE: A `default` export cannot be provided by an `export * from "mod"` declaration.', 1)
    prior = r.bind("*null*")
    with loop(r, "ExportEntry Record", f"{m}.[[StarExportEntries]]") as e:
        target = imported(r, before, m, e, 1)
        answer = r.bind(f"{target}.ResolveExport({name}, {seen})", 1)
        before[r.index] = {target: "Module"}
        r.expect(f"If {answer} is ~ambiguous~, return ~ambiguous~.", 1)
        r.expect(f"If {answer} is not *null*, then", 1)
        r.expect(f"Assert: {answer} is a ResolvedBinding Record.", 2)
        r.expect(f"If {prior} is *null*, then", 2)
        r.expect(f"Set {prior} to {answer}.", 3)
        collision(r, answer, prior, earlier)
    r.expect(f"Return {prior}.")
    return fallback


def read(rule):
    r = Reader(rule)
    m, name = rule.receiver, r.names["_exportName_"]
    earlier = rule.module_edition == "earlier"
    if rule.clause == SYNTHETIC:
        if not earlier:
            r.expect(f'NOTE: This implementation of ResolveExport does not use {r.names["_resolveSet_"]}.')
        r.expect(f"If {m}.[[ExportNames]] does not contain {name}, return *null*.")
        r.expect(f"Return ResolvedBinding Record {{ [[Module]]: {m}, [[BindingName]]: {name} }}.")
        r.finish()
        return None
    if rule.clause != RESOLVE:
        raise ValueError(f"unknown export resolver {rule.label}")
    seen = r.names["_resolveSet_"]
    before = {}
    circular = cycle(r, m, name, seen)
    field = local(r, m, name)
    indirect(r, before, m, name, seen, rule.module_edition)
    fallback = stars(r, before, m, name, seen, earlier)
    r.finish()
    return Plan(before, circular, fallback, field, earlier)


def emit(rule):
    p = read(rule)
    if p is None:
        return """fn Module::synthetic_resolve(names: List<JSString>, query: Module::Query, seen: List<Module::Query>) → Module::Search {
    if names.any(λ name => name == query.name) {
        ResolvedExport(Success(Module::Resolved::mk(query.module_id, DirectName(query.name))), seen)
    } else {
        ResolvedExport(NoExport, seen)
    }
}"""
    # The 2025 conditions split two different namespace/name pairs
    # from the case of two unequal strings. Keep both arms explicit.
    mixed = """        (NamespaceName, DirectName(_)) => false,
        (DirectName(_), NamespaceName) => false,""" if p.earlier else "        _ => false,"
    equality = f"""fn Module::same_binding_name(a, b: Module::BindingName) → Bool {{
    match (a, b) {{
        (NamespaceName, NamespaceName) => true,
        (DirectName(x), DirectName(y)) => x == y,
{mixed}
    }}
}}"""
    branches = f"""fn Module::default_name → JSString {{ JSString::ascii("default") }}

fn Module::search_entries(
    next: Module::Resolver,
    source: Module::Source,
    query: Module::Query,
    seen: List<Module::Query>,
) → Module::Search {{
    let exports := source.exports;
    match exports.locals.find_by(λ x => x.external, query.name) {{
        Some(e) => ResolvedExport(
            Success(Module::Resolved::mk(query.module_id, DirectName(e.{p.local}))), seen,
        ),
        None => match exports.indirect.find_by(λ x => x.external, query.name) {{
            Some(e) => Module::follow_export(next, source.loaded, e, seen),
            None => {{
                if query.name == Module::default_name {{
                    ResolvedExport({p.default}, seen)
                }} else {{
                    Module::scan_stars(next, source.loaded, query.name, exports.stars, seen, NoExport)
                }}
            }},
        }},
    }}
}}

fn Module::text_resolve(
    next: Module::Resolver,
    source: Module::Source,
    query: Module::Query,
    seen: List<Module::Query>,
) → Module::Search {{
    if seen.any(λ r => query.module_id == r.module_id && query.name == r.name) {{
        ResolvedExport({p.cycle}, seen)
    }} else {{
        Module::search_entries(next, source, query, seen ++ [query])
    }}
}}"""
    return "\n\n".join((equality, STARS, branches))


STARS = """fn Module::combine(prior, part: Module::Resolution) → Module::Resolution {
    match part {
        Ambiguous => Ambiguous,
        NoExport => prior,
        Success(x) => match prior {
            NoExport => Success(x),
            Ambiguous => Ambiguous,
            Success(y) => {
                if x.module_id == y.module_id && Module::same_binding_name(x.binding, y.binding) {
                    Success(y)
                } else {
                    Ambiguous
                }
            },
        },
    }
}

fn Module::scan_stars(
    next: Module::Resolver,
    loaded: List<Module::Loaded>,
    name: JSString,
    stars: List<Module::Request>,
) → List<Module::Query> → Module::Resolution → Module::Search {
    match stars {
        [] => λ seen prior => ResolvedExport(prior, seen),
        [request, .._] with (more) => λ seen prior => match Module::get_imported_module(loaded, request) {
            None => InvalidGraph,
            Some(id) => match next(Module::Query::mk(id, name), seen) {
                InvalidGraph => InvalidGraph,
                NoDepth => NoDepth,
                ResolvedExport(part, after) => match Module::combine(prior, part) {
                    Ambiguous => ResolvedExport(Ambiguous, after),
                    NoExport => more(after, NoExport),
                    Success(r) => more(after, Success(r)),
                },
            },
        },
    }
}

fn Module::follow_export(
    next: Module::Resolver,
    loaded: List<Module::Loaded>,
    entry: Module::ReExport,
    seen: List<Module::Query>,
) → Module::Search {
    match Module::get_imported_module(loaded, entry.request) {
        None => InvalidGraph,
        Some(id) => match entry.import_name {
            NamespaceImport => ResolvedExport(Success(Module::Resolved::mk(id, NamespaceName)), seen),
            NamedImport(key) => next(Module::Query::mk(id, key), seen),
        },
    }
}"""
