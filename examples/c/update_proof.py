"""Build a source certificate from each store and combine it with every matching getter."""

from pathlib import Path

import fields
import footprint
from k1 import require
from read import sha256, source_text

IMPORTS = footprint.IMPORTS + """
import examples::c::update::pair;
"""


def job(row):
    machine = row["machine"]
    plan = footprint.Shape(tuple(bytes.fromhex(x) for x in machine["lines"]),
                           machine["offset"], machine["size"], machine["features"], machine["value"])
    return row["name"], machine["start"], plan


def setter(unit, data, row, index):
    path = f"Object::Frame::{unit['id']}"
    entry = f"{path}::Entry{index}"
    tag = f"{unit['id']}_store{index}"
    row["theorem"] = f"C::Source::Update::Tests::{tag}::store_checked"
    rhs = f"literal({row['literal']})" if "literal" in row else "argument"
    values = row["measurement"]["values"]
    size, align, delta, extent, alignment, _, width = values
    parts = {k: data[slice(*span)] for k, span in row["spans"].items()}
    require({k: sha256(v) for k, v in parts.items()} == row["sha256"], "selected bytes changed")
    selection = "\n\n".join(source_text(k, v) for k, v in parts.items())
    return f"""namespace C::Source::Update::Tests::{tag} {{
{selection}

    fn input → Input {{ Input::mk(Expanded::declaration, Expanded::member, Expanded::body) }}

    fn spec → Definition {{
        Definition::mk(b"{row['name']}", b"{row['record']}", b"{row['field']}", Width::{row['width']}, Right::{rhs})
    }}

    fn slot → Field::Selection(spec.width.kind()) {{
        Field::Selection::mk({size}, {align}, {delta}, {extent}, {alignment},
            by omega, by omega, {{ have h: {width} <= {extent} := by omega; h }})
    }}

    theorem source: read(input) = Some(spec) {{ Refl() }}

    theorem measured: slot.matches({values}) = true {{ Refl() }}

    theorem store_checked: Certificate({path}::object, {path}::abi, input, spec, slot, {values}, {entry}::code) {{
        Certificate::mk(source, measured, {entry}::accepted)
    }}
}}"""


def part(unit):
    raw = Path(unit["object"]).read_bytes()
    data = Path(unit["expansion"]).read_bytes()
    require(sha256(raw) == unit["object_sha256"] and sha256(data) == unit["input_sha256"],
            "the object or expansion changed")
    decls = [footprint.part(unit["id"], raw, [job(row) for row in unit["assignments"]], unit["abi"])]
    for i, row in enumerate(unit["assignments"]):
        decls.append(setter(unit, data, row, i))
        for getter in row["getters"]:
            label = "Object::Frame::" + unit["id"]
            getter["theorem"] = f"C::{label}::item{getter['index']}::checked"
            decls.append(fields.item(getter["index"], getter, getter["attempt"]["selection"], data, label))
    return "\n\n".join(decls)


def pairs(units):
    """A Pair shares its ABI, member, measured layout and scalar type by construction."""
    for left in units:
        for i, row in enumerate(left["assignments"]):
            for right in units:
                for other in right["assignments"]:
                    if (left["abi"], row["record"], row["field"]) != (right["abi"], other["record"], other["field"]):
                        continue
                    for getter in other["getters"]:
                        a = "Object::Frame::" + left["id"]
                        b = "Object::Frame::" + right["id"]
                        src = f"{left['id']}_store{i}"
                        read = f"{b}::item{getter['index']}"
                        name = f"{src}_then_{right['id']}_item{getter['index']}"
                        values = row["measurement"]["values"]
                        found = getter["attempt"]["values"]
                        yield dict(setter=row["name"], writer=left["id"], getter=getter["function"], reader=right["id"],
                                   theorem="C::Source::Update::Tests::" + name), f"""
    theorem {name}: Pair(
        {a}::abi, {src}::spec, {src}::slot,
        {a}::object, {src}::input, {values}, {a}::Entry{i}::code,
        {b}::object, {read}::input, {found}, b"{getter['function']}",
    ) {{
        Pair::mk({src}::store_checked, {read}::checked)
    }}"""


def proof(builds):
    units = [u for b in builds.values() for u in b["units"]]
    claims = [IMPORTS, *(part(u) for u in units)]
    compare = []
    for info, term in pairs(units):
        if not compare:
            claims.append("namespace C::Source::Update::Tests {")
        claims.append(term)
        compare.append(info)
    if compare:
        claims.append("}")
    return "\n\n".join(claims) + "\n", compare
