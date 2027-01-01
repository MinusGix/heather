"""GetExportedNames visits module identities, independent of a requested key."""
from dataclasses import dataclass
import re

from module_reader import imported, loop
from module_schema import TEXT_NAMES, SYNTHETIC_NAMES
from references import Reader


@dataclass(frozen=True)
class Plan:
    before: dict
    first: str
    excluded: str


def explicit(r, m, names):
    order = []
    for _ in range(2):
        if r.index >= len(r.lines):
            raise ValueError("missing explicit export loop")
        source = "Local" if ".[[LocalExportEntries]]" in r.lines[r.index] else "Indirect"
        with loop(r, "ExportEntry Record", f"{m}.[[{source}ExportEntries]]") as e:
            message = ("provides the direct binding for this export" if source == "Local"
                       else "imports a specific binding for this export")
            r.expect(f"Assert: {m} {message}.", 1)
            r.expect(f"Assert: {e}.[[ExportName]] is not *null*.", 1)
            r.expect(f"Append {e}.[[ExportName]] to {names}.", 1)
        order.append(source)
    if len(set(order)) != 2:
        raise ValueError("expected distinct local and indirect export loops")
    return order[0]


def read(rule):
    r = Reader(rule)
    m = rule.receiver
    if rule.clause == SYNTHETIC_NAMES:
        if rule.module_edition != "earlier":
            star_set = r.names["_exportStarSet_"]
            r.expect(f"NOTE: This implementation of GetExportedNames does not use {star_set}.")
        r.expect(f"Return {m}.[[ExportNames]].")
        r.finish()
        return None
    if rule.clause != TEXT_NAMES:
        raise ValueError(f"unexpected export enumeration {rule.label}")
    seen = r.names["_exportStarSet_"]
    r.expect(f"Assert: {m}.[[Status]] is not ~new~.")
    r.expect(f"If {seen} is not present, set {seen} to a new empty List.")
    r.expect(f"If {seen} contains {m}, then")
    r.expect("Assert: We've reached the starting point of an `export *` circularity.", 1)
    r.expect("Return a new empty List.", 1)
    r.expect(f"Append {m} to {seen}.")
    names = r.bind("a new empty List")
    first = explicit(r, m, names)
    before = {}
    with loop(r, "ExportEntry Record", f"{m}.[[StarExportEntries]]") as e:
        target = imported(r, before, m, e, 1)
        child = r.bind(f"{target}.GetExportedNames({seen})", 1)
        before[r.index] = {target: "Module"}
        key = r.bind_between("For each element ", f" of {child}, do", 1)
        excluded, = r.match(re.escape(f"If {key} is not ") + r'\*"([a-z]+)"\*, then', 2)
        r.expect(f"If {names} does not contain {key}, then", 3)
        r.expect(f"Append {key} to {names}.", 4)
    r.expect(f"Return {names}.")
    r.finish()
    return Plan(before, first, excluded)


def emit(rule):
    p = read(rule)
    if p is None:
        return """fn Module::synthetic_names(names: List<JSString>, seen: List<ℕ>) → Module::NameSearch {
    Enumerated(names, seen)
}"""
    left = "entries.locals.map(λ e => e.external)"
    right = "entries.indirect.map(λ e => e.external)"
    if p.first == "Indirect":
        left, right = right, left
    return f"""fn Module::explicit_names(entries: Module::Exports) → List<JSString> {{
    {left} ++ {right}
}}

fn Module::inherit_name(names: List<JSString>, key: JSString) → List<JSString> {{
    if key == JSString::ascii("{p.excluded}") {{
        names
    }} else {{
        if names.any(λ n => n == key) {{ names }} else {{ names ++ [key] }}
    }}
}}

fn Module::inherit_names(incoming: List<JSString>) → List<JSString> → List<JSString> {{
    match incoming {{
        [] => λ names => names,
        [key, ..rest] with (more) => λ names => more(Module::inherit_name(names, key)),
    }}
}}

fn Module::collect_stars(
    next: Module::Enumerator,
    loaded: List<Module::Loaded>,
    requests: List<Module::Request>,
) → List<ℕ> → List<JSString> → Module::NameSearch {{
    match requests {{
        [] => λ seen names => Enumerated(names, seen),
        [r, ..rest] with (more) => λ seen names => match Module::get_imported_module(loaded, r) {{
            None => MissingModule,
            Some(id) => match next(id, seen) {{
                MissingModule => MissingModule,
                NamesLimit => NamesLimit,
                Enumerated(xs, after) => more(after, Module::inherit_names(xs, names)),
            }},
        }},
    }}
}}

fn Module::text_names(next: Module::Enumerator, source: Module::Source, id: ℕ, seen: List<ℕ>) → Module::NameSearch {{
    if seen.any(λ x => x == id) {{
        Enumerated([], seen)
    }} else {{
        Module::collect_stars(next, source.loaded, source.exports.stars, seen ++ [id],
            Module::explicit_names(source.exports))
    }}
}}"""
