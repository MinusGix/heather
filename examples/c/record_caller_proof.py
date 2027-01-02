"""Check the caller's complete bytes against the two imported definitions."""

from record_proof import PREFIX, symbol
from spelling import propose, quote

HEADER = """import self::first::comparison;
import self::second::comparison;
import self::chain;
import examples::c::tactic::calls;
import examples::c::tactic::relabel;
import examples::c::tactic::scan_codes;
import std::core::option;
import std::core::result;
import std::data::list::list;"""


def calls(plan):
    m = plan.model.upper()
    f, g = f"First::{m}", f"Second::{m}"
    root = symbol(plan.first.root)
    args = plan.first.args
    return f"""namespace {plan.name} {{
    fn argument(a: Args) → Args {{ Forward::single(a, {root}) }}

    theorem calls({plan.first.bind}):
        Forward::Calls({f}::model, Outer::Expanded::file, Outer::label,
            first({args}), second({args}, argument(a)))
    {{
        by c_calls(Outer::route, chain({args}, argument(a), Refl()),
            {f}::old, {g}::old, {f}::declared, {g}::declared,
            by c_relabel(Outer::label, {f}::closed, {f}::declared))
    }}

    theorem run({plan.first.bind}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable({f}::model, First::Old::Expanded::file, a, s, {root}),
        init: Named::Initial({f}::model, First::Old::Expanded::file, a, m, {f}::Inferred::fields({args}))):
        Forward::Run({f}::model, Outer::Expanded::file, Outer::label, first({args}),
            second({args}, argument(a)), saved({args}), s, m)
    {{
        Forward::Run::mk(calls({args}), execute({args}, argument(a), Refl(), s, m, live, init))
    }}
}}"""


def caller(data, name, plans):
    first = next(iter(plans.values()))
    src, dst = symbol(first.first.root), symbol(first.second.root)
    prefix = PREFIX + "Outer"
    code = f"""{HEADER}

namespace {prefix} {{
    fn Expanded::file → Text {{ {quote(data)} }}

{propose(data).declarations("file", codes=True)}

    fn label → Text {{ {symbol(name)} }}

    theorem route: Forward::Route(Expanded::file, label, First::decls, Second::decls, {src}, {dst}) {{
        by c_route(First::checked, Second::checked, scanned)
    }}
}}
"""
    roots = [prefix + "::route"]
    for plan in plans.values():
        code += "\n" + calls(plan) + "\n"
        roots.extend(plan.name + "::" + k for k in ("calls", "run"))
    return code, roots
