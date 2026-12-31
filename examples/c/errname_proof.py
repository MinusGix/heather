"""Connect the checked copy edit to all expanded error-name switches."""

from itertools import product
from pathlib import Path

import errname_input as names
from flag_clients import digest
from k1 import check, heather, require
from read import sha256
from strings_input import source
from strings_proof import fragments

HEADER = """import examples::c::errname::compare;
import std::core::option;
import std::core::result;
import std::data::list::list;
"""


def unit(i, row, provider):
    data = Path(row["expansion"]).read_bytes()
    require(row["profile"] == provider["profile"] and row["driver"] == provider["driver"], "wrong provider")
    body = names.source(data, row, row["profile"] == "mingw")
    x = fragments(provider)
    return f"""namespace C::Source::Strings::Build{i} {{
{source(*x["forward"])}

    namespace Edited {{
{source(*x["scan"], edited=True)}
    }}
}}

namespace C::Source::ErrName::Build{i} {{
{body}

    theorem valid: program.valid() = true {{ Refl() }}
}}"""


def link(i, j):
    file = f"Build{i}::input"
    p = f"Build{i}::program"
    x = f"Strings::Build{j}::input"
    y = f"Strings::Build{j}::Edited::input"
    return f"""namespace Caller{i}Copy{j} {{
    theorem change: Edit({file}, {p}, {x}, {y}, Strings::Build{j}::err) {{
        Edit::mk(Link::mk(Build{i}::parsed, Refl(), Refl()),
            Link::mk(Build{i}::parsed, Refl(), Refl()),
            Strings::Build{j}::parsed, Strings::Build{j}::Edited::parsed, Refl())
    }}

    theorem equivalent: {file}.Equivalent({x}, {y}) {{
        change.equivalent
    }}

    theorem answers(fmt: Formatter, a: Args, text: Text,
        hit: {p}.pick(a.err) = Some(text), held: a.Holds(text)):
        {file}.Answers({x}, fmt, a, text) ∧ {file}.Answers({y}, fmt, a, text)
    {{
        change.answers(Build{i}::valid, fmt, a, text, hit, held)
    }}

    theorem default_request(fmt: Formatter, a: Args, miss: {p}.pick(a.err) = None,
        ptr: Store::Pointer, after: Store::Cells):
        {file}.Returns({x}, fmt, a, ptr, after)
            ↔ ptr = a.buf ∧ a.Holds({p}.format) ∧ a.formats(fmt, after)
    {{
        change.original.fallback(fmt, a, miss, ptr, after)
    }}
}}"""


def compare(i, j, same):
    p, q = f"Build{i}::program", f"Build{j}::program"
    if same:
        return f"""    theorem same_{i}_{j}: {p} = {q} {{ Refl() }}"""
    return f"""    theorem compare_{i}_{j}: Comparison({p}, {q}) {{
        Comparison::mk(Refl(), Refl())
    }}

    theorem numbers_{i}_{j}(k: u32): {p}.pick(k) = {q}.pick(k)
        ↔ {p}.pick(k).is_some() = {q}.pick(k).is_some()
    {{
        compare_{i}_{j}.numbers(k)
    }}

    theorem names_{i}_{j}(k: u32, text: Text, hit: {p}.pick(k) = Some(text)):
        ∃ j: u32, code({q}.cases, text) = Some(j) ∧ {q}.pick(j) = Some(text)
    {{
        compare_{i}_{j}.names(k, text, hit)
    }}"""


def proposal(rows, providers):
    parts = [HEADER]
    for i, (row, provider) in enumerate(zip(rows, providers, strict=True)):
        parts.append(unit(i, row, provider))
    parts.append("namespace C::Source::ErrName {")
    for i, j in product(range(len(rows)), repeat=2):
        same = rows[i]["profile"] == rows[j]["profile"]
        if same:
            parts.append(link(i, j))
        if not same or i < j:
            parts.append(compare(i, j, same))
    parts.append("}\n")
    return "\n\n".join(parts)


def prove(folder, name, text):
    path = folder / (name + ".hthr")
    wire = path.with_suffix(".k1")
    path.write_text(text)
    heather("fmt", "--write", "--quiet", path, seconds=300)
    result = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    return {**result, "proposal_sha256": sha256(text.encode()), "sha256": digest(path), "wire_sha256": digest(wire)}
