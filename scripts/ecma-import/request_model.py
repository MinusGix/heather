"""Read ImportEntry names, request equality and the loaded-module search."""
from dataclasses import dataclass
import re

from module_schema import EQUAL, IMPORTED, LOCAL_NAMES
from references import Reader
from source import PARAMETER


@dataclass(frozen=True)
class Comparison:
    different: str
    count: str
    absent: str
    complete: str


def returns(r, prefix, depth=0):
    bit, = r.match(re.escape(prefix) + r"\*(true|false)\*\.", depth)
    return bit


def comparison(r):
    left, right = r.names["_left_"], r.names["_right_"]
    different = returns(r, f"If {left}.[[Specifier]] is not {right}.[[Specifier]], return ")
    xs = r.bind(f"{left}.[[Attributes]]")
    ys = r.bind(f"{right}.[[Attributes]]")
    nx = r.bind(f"the number of elements in {xs}")
    ny = r.bind(f"the number of elements in {ys}")
    count = returns(r, f"If {nx} ≠ {ny}, return ")
    x = r.bind_between("For each ImportAttribute Record ", f" of {xs}, do")
    y, absent = r.match(
        re.escape(f"If {ys} does not contain an ImportAttribute Record ") + f"({PARAMETER.pattern})"
        + re.escape(f" such that {x}.[[Key]] is ") + r"\1\.\[\[Key\]\]"
        + re.escape(f" and {x}.[[Value]] is ") + r"\1\.\[\[Value\]\], return \*(true|false)\*\.", 1)
    if y in r.bound:
        raise ValueError("duplicate attribute binding")
    return Comparison(different, count, absent, returns(r, "Return "))


def search(r):
    ref, request = r.names["_referrer_"], r.names["_request_"]
    var = "(" + PARAMETER.pattern + ")"
    item, records = r.match(
        r'\[declared="(\w+)"\] Let ' + var + " be a List consisting of each LoadedModuleRequest Record "
        + r"_\1_" + re.escape(f" of {ref}.[[LoadedModules]] such that ModuleRequestsEqual(")
        + r"_\1_" + re.escape(f", {request}) is *true*."))
    item = f"_{item}_"
    if not PARAMETER.fullmatch(item) or item == records or r.bound.intersection((records, item)):
        raise ValueError("duplicate or invalid loaded request binding")
    r.bound.update((records, item))
    r.expect(f"Assert: {records} has exactly one element, since LoadRequestedModules has completed successfully "
             f"on {ref} prior to invoking this abstract operation.")
    record = r.bind(f"the sole element of {records}")
    r.expect(f"Return {record}.[[Module]].")
    return {item: "LoadedModuleRequest"}


def read(rule):
    r = Reader(rule)
    result = None
    if rule.clause == LOCAL_NAMES:
        entries = r.names["_importEntries_"]
        names = r.bind("a new empty List")
        entry = r.bind_between("For each ImportEntry Record ", f" of {entries}, do")
        r.expect(f"Append {entry}.[[LocalName]] to {names}.", 1)
        r.expect(f"Return {names}.")
    elif rule.clause == EQUAL:
        result = comparison(r)
    elif rule.clause == IMPORTED:
        result = search(r)
    else:
        raise ValueError(f"unexpected module request rule {rule.label}")
    r.finish()
    return result


def emit(rule):
    p = read(rule)
    if rule.clause == LOCAL_NAMES:
        return """fn Module::imported_local_names(entries: List<Module::ImportEntry>) → List<JSString> {
    entries.map(λ entry => entry.local_name)
}"""
    if rule.clause == EQUAL:
        return f"""fn Module::requests_equal(left, right: Module::Request) → Bool {{
    if left.specifier == right.specifier {{
        if left.attributes.len() == right.attributes.len() {{
            if left.attributes.all(λ l => right.attributes.any(λ r => l.key == r.key && l.value == r.value)) {{
                {p.complete}
            }} else {{
                {p.absent}
            }}
        }} else {{
            {p.count}
        }}
    }} else {{
        {p.different}
    }}
}}"""
    return """fn Module::get_imported_module(loaded: List<Module::Loaded>, request: Module::Request) → Option<ℕ> {
    match loaded.filter(λ row => Module::requests_equal(row.request(), request)) {
        [record] => Some(record.module_id),
        _ => None,
    }
}"""
