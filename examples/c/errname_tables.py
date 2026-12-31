"""Check relative table addresses, signed entries and all caller destinations."""

from errname_cover import decoded, tuple_term
from errname_link import group
from errname_path import fragment
from k1 import require

HEADER = """import self::arms;
import examples::c::errname::switch;
import std::core::option;
import x86::Thread::Decoded;
"""


def grid(name, table):
    data = bytes.fromhex(table["table"]["raw"])
    require(len(data) == 4 * len(table["rows"]), "wrong table size")
    values = [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]
    words = ", ".join(map(str, values))
    return f"""    fn {name} → Grid {{
        Grid::mk({fragment(table['code'])}, {table['rel']}, {fragment(table['table'])}, [{words}])
    }}

    theorem {name}_ok: Grid::Checked(build, Group::{name}, {name}) {{
        Grid::Checked::mk({decoded(f"indirect(build, {name}.rel)")}, Refl(), Refl(), Refl())
    }}"""


def shared(i, path):
    a, b = path["tables"]
    return f"""namespace C::Object::ErrName::Caller{i} {{
{grid("system", a)}

{grid("resolver", b)}

    fn tables → Tables {{ Tables::mk({path["entry"]}, system, resolver) }}

    theorem loads: Tables::Checked(build, tables) {{ Tables::Checked::mk(system_ok, resolver_ok) }}
}}"""


def linked(item, provider):
    ns = f'ErrName::Caller{item["caller"]}'
    count = len(item["paths"]["arms"])
    checks = tuple_term(["Refl()"] * count)
    return f"""namespace {group(item, provider)} {{
    theorem destinations: ErrName::Switch(caller, pair, {ns}::tables, rows) {{
        ErrName::Switch::mk(covered, {ns}::loads, {checks})
    }}
}}"""


def proposal(links, providers):
    parts = [HEADER]
    seen = set()
    for item in links:
        if item["version"] == "forward":
            i = item["caller"]
            if i not in seen:
                seen.add(i)
                parts.append(shared(i, item["paths"]))
            parts.append(linked(item, providers[item["copy"]]))
    return "\n\n".join(parts) + "\n"
