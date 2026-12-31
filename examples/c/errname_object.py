"""Attach all code fragments of uv_err_name_r to a single checked, relocated interval."""

from pathlib import Path

from errname_cover import tuple_term
from errname_input import NAME
from errname_link import group
from k1 import require
import lift_code
import lift_input
from read import sha256
from relocate import Mapping


def measure(caller, item):
    obj = Path(caller["object"])
    exe = Path(item["image"]["image"])
    mapping = Mapping(obj, obj.read_bytes(), exe, Path(item["map"]))
    row, data = lift_input.read(obj, NAME, image=exe, mapping=mapping)
    require(row["object_sha256"] == caller["object_sha256"] == sha256(data), "different caller object")
    require(row["linked"]["address"] == item["image"]["entry"]
            and row["linked"]["sha256"] == item["image"]["sha256"]
            and row["linked"]["map_sha256"] == item["map_sha256"], "changed caller placement")
    return row


def inputs(record):
    return [measure(record["callers"][item["caller"]], item)
            for item in record["links"] if item["version"] == "forward"]


PART = "Fragment::Part::mk(Refl(), Refl())"


def name(item):
    return f'Image{item["caller"]}Copy{item["copy"]}'


def bind(item, provider, row):
    fn = f"Lift::{name(item)}::{lift_code.symbol(row)}"
    owner = f"ErrName::Caller{item['caller']}"
    header = owner + "::header"
    tables = owner + "::tables"
    proof = "ErrName::Case::Inside::mk(" + ", ".join([PART] * 4 + ["Refl()", "Refl()", PART, PART]) + ")"
    arms = range(len(item["paths"]["arms"]))
    cases = "\n\n".join(f"""    theorem placed{k}: ErrName::Case::Inside(routine, provider, row{k}) {{
        {proof}
    }}""" for k in arms)
    blocks = tuple_term([PART] * len(item["header"]))
    grid = f"ErrName::Grid::Inside::mk({PART}, Refl())"
    return f"""namespace {group(item, provider)} {{
    fn routine → Fragment {{ Fragment::mk({tables}.pc, {fn}::bytes) }}

    fn provider → Fragment {{ Fragment::mk({item["image"]["copy"]}, body) }}

{cases}

    theorem positions: ErrName::Placement(routine, provider, {tables}, rows, {header}, printer) {{
        ErrName::Placement::mk(Refl(), Refl(), {blocks}, {grid}, {grid},
            {tuple_term([f"placed{k}" for k in arms])},
            ErrName::Print::Inside::mk({PART}, {PART}, {PART}))
    }}

    theorem installed: ErrName::Relocated(caller, pair, {tables}, rows, {header}, printer,
        Lift::{name(item)}::object, {fn}::interval, Lift::{name(item)}::addresses, provider)
    {{
        ErrName::Relocated::mk(dispatch, {fn}::matched, Refl(), Refl(), Refl(), positions)
    }}
}}"""


def proposal(links, providers, rows):
    parts = ["import self::printer;\nimport examples::c::errname::relocated;\n" + lift_code.imports(rows)]
    originals = [link for link in links if link["version"] == "forward"]
    for item, row in zip(originals, rows, strict=True):
        parts.append(lift_code.unit(name(item), Path(row["file"]).read_bytes(), [row]))
        parts.append(bind(item, providers[item["copy"]], row))
    return "\n\n".join(parts) + "\n"
