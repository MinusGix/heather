#!/usr/bin/env python3
"""Extend an audit with one checked integer conversion or compare two implementations.

Use a trusted inventory and build. Reproduce the chosen expansion and read
the original object again before measuring the member and checking the proof.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

import audit
import fields
import leaves
import object_tables
from accessors import ID, observations
from compile_commands import Compilation, profile
from k1 import ROOT, check
from read import Unsupported, invoke, preprocess, sha256, source_text


GET = re.compile(rb"int\s+(?P<name>" + ID + rb")\s*\(\s*(?P<readonly>const\s+)?(?P<record>" + ID +
                 rb")\s*\*\s*(?P<arg>" + ID + rb")\s*\)\s*\{\s*return\b\s*(?P<minus>-)?\s*"
                 rb"(?P=arg)\s*->\s*(?P<field>" + ID + rb")\s*;\s*\}")
IMPORTS = fields.IMPORTS.replace("audit.py --prove-fields", "conversions.py") + """import examples::c::convert::file;
import examples::c::convert::controls;
"""
COFF = "import examples::c::object::directory;\nimport std::data::bytes;\n"


def reopen(unit, fn):
    i = unit["entry"]
    row = json.loads(Path(unit["database"]).read_bytes())[i]
    job = Compilation.from_row(i, row)
    target, std = profile(invoke(job.probe, b"", job.directory))
    receipt = {}
    _, expanded = preprocess(Compilation.source(i, row), target, std, [], receipt, job)
    for key in ("build", "source", "source_sha256", "input_sha256", "target", "std", "preprocess"):
        if unit[key] != receipt[key]:
            raise Unsupported(f"changed {key} since inventory")
    path = audit.output_file(row, job)
    file = path.read_bytes()
    if target != unit["profile"] or str(path) != unit["object"] or sha256(file) != unit["object_sha256"]:
        raise Unsupported("changed target or object since inventory")
    if audit.symbols(path).get(fn["function"]) != fn["symbol"]:
        raise Unsupported("changed text symbol since inventory")
    return expanded, file


def identify(unit, fn, expanded):
    index = leaves.offsets(unit, expanded, (GET,)) if "gcc_info" in unit else {}
    loc = leaves.definition(fn, index)
    part = expanded[slice(*loc)] if loc else b""
    m = GET.fullmatch(part)
    if not m or m["name"].decode() != fn["function"]:
        raise Unsupported("expected a single int function returning a member or its negation")
    aliases = list(re.finditer(rb"\btypedef\s+struct\s+" + ID + rb"\s+" + m["record"] + rb"\s*;", expanded))
    if len(aliases) != 1:
        raise Unsupported("expected one typedef for a named struct")
    info = {k: m[k].decode() for k in ("name", "record", "field")}
    info.update(readonly=bool(m["readonly"]), minus=bool(m["minus"]), alias=aliases[0].span())
    return {"rule": "conversion", "definition": loc, "definition_sha256": sha256(part), "selection": info}


def measure(dest, unit, expanded, info):
    record, name, field = (info[k] for k in ("record", "name", "field"))
    param = ("const " if info["readonly"] else "") + record
    member = f"((({record} *)0)->{field})"
    probe = f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(int) == 4 && sizeof(void *) == 8, "target");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_conversion_probe[] = {{
    sizeof({record}), _Alignof({record}), __builtin_offsetof({record}, {field}),
    sizeof({member}), _Alignof(__typeof__({member})),
    __builtin_types_compatible_p(__typeof__(&{name}), int (*)({param} *))
        ? _Generic(&{member}, long *: 1, long long *: 1, unsigned *: 2, unsigned long *: 2, default: 0)
        : 0, sizeof({member})
}};
""".encode()
    return observations(dest, unit, expanded, probe, 7)


def choose(unit, file, fn, detail):
    start = fn["symbol"]["offset"]
    table = object_tables.elf if unit["profile"] == "linux" else object_tables.coff
    pos = table(file)[2] + start
    # Each alternative still has to match every byte in Heather.
    _, _, off, extent, alignment, tag, width = detail["values"]
    if (tag, extent, alignment, width) == (1, 8, 8, 8) and detail["selection"]["minus"]:
        expr = "negative64"
        alternatives = {0x48: ("load_negate", 6), 0x31: ("subtract_low", 5)}
    elif (tag, extent, alignment, width) == (2, 4, 4, 4) and not detail["selection"]["minus"]:
        expr = "unsigned32"
        alternatives = {0x8b: ("load", 3)}
    else:
        raise Unsupported("expected negation of a signed 64-bit member or a plain unsigned 32-bit read")
    if pos >= len(file) or file[pos] not in alternatives:
        raise Unsupported("no instruction rule for the first opcode")
    form, base = alternatives[file[pos]]
    size = base + (0 if off == 0 else 1 if off < 128 else 4)
    if fn["symbol"]["size"] not in (size, None):
        raise Unsupported("the symbol has a different length")
    detail.update(expression=expr, form=form, code=file[pos:pos + size].hex())
    return size


def term(namespace, expanded, start, detail, split_coff):
    info, values = detail["selection"], detail["values"]
    names = ", ".join(f'b"{info[k]}"' for k in ("name", "record", "field"))
    size, align, off, extent, alignment, _, width = values
    return f"""
namespace C::{namespace} {{
{source_text("declaration", expanded[slice(*info["alias"])])}

{source_text("body", expanded[slice(*detail["definition"])])}

    fn input → Field::Input {{ Field::Input::mk(Expanded::declaration, Expanded::body) }}

    fn spec → Convert::Body {{
        Convert::Body::mk({names}, {str(info["readonly"]).lower()}, Convert::Expr::{detail["expression"]})
    }}

    fn selected → Field::Selection(spec.expr.kind()) {{
        Field::Selection::mk({size}, {align}, {off}, {extent}, {alignment},
            by omega, by omega, {{ have h: {width} <= {extent} := by omega; h }})
    }}

    fn form → Convert::Form {{ Convert::Form::{detail["form"]} }}

{object_tables.leaf(info["name"], start, "form.code(abi, selected.offset).bytes()", split_coff=split_coff)}

    theorem checked: Convert::Certificate(object, abi, input, spec, selected, {values}, form) {{
        Convert::Certificate::mk(Refl(), Refl(), Refl(), present,
            Code::encoded([], form.code(abi, selected.offset), Refl()))
    }}
}}
"""


def select(units, name):
    rows = [(u, f) for u in units for f in u["definitions"] if f["function"] == name]
    if len(rows) != 1:
        raise Unsupported("expected exactly one definition of the requested function")
    unit, fn = rows[0]
    if (fn.get("symbol") or {}).get("binding") != "T":
        raise Unsupported("expected a global text symbol")
    return unit, fn


def prepare(unit, fn, dest, namespace):
    expanded, file = reopen(unit, fn)
    detail = identify(unit, fn, expanded)
    dest.mkdir()
    (dest / "unit.i").write_bytes(expanded)
    (dest / ("unit.o" if unit["profile"] == "linux" else "unit.obj")).write_bytes(file)
    probe = measure(dest, unit, expanded, detail["selection"])
    detail.update(probe=probe, values=probe["values"])
    size = choose(unit, file, fn, detail)
    windows = unit["profile"] == "mingw"
    body = term(namespace, expanded, fn["symbol"]["offset"], detail, file if windows else None)
    return detail, size, fields.bodies(unit["profile"], file, [body], namespace=namespace)


def extend(inventory, name, out):
    raw = inventory.read_bytes()
    units = json.loads(raw)
    unit, fn = select(units, name)
    if "certificate" in fn:
        raise Unsupported("function already checked in this inventory")
    out.mkdir(parents=True)
    dest = out.resolve() / "conversion"
    detail, size, body = prepare(unit, fn, dest, "IntProof")
    source, wire = dest / "proof.hthr", dest / "proof.k1"
    source.write_text(IMPORTS + (COFF if unit["profile"] == "mingw" else "") + body)
    report = check(source.relative_to(ROOT), wire=wire, seconds=1200, arena_fuel=2_000_000_000)
    detail.update(proof=str(source), previous_inventory=str(inventory.resolve()), previous_sha256=sha256(raw))
    if "attempt" in fn:
        detail["previous_attempt"] = fn["attempt"]
    fn["attempt"] = detail
    fn["certificate"] = {"kind": "converted body", "theorem": "C::IntProof::checked",
                         "contract": "C::Convert::Certificate::get", "code_bytes": size,
                         "verification": report, "wire_sha256": sha256(wire.read_bytes())}
    audit.report(out, units)
    print(name, detail["expression"], detail["form"], detail["code"], flush=True)


def compare(left, right, name, out):
    """Generate both certificates from the original files and require one typed input in Heather."""
    a, f = select(json.loads(left.read_bytes()), name)
    b, g = select(json.loads(right.read_bytes()), name)
    if a["profile"] != b["profile"]:
        raise Unsupported("expected the same ABI for this comparison")
    out.mkdir(parents=True)
    terms = [IMPORTS, "import examples::c::convert::compare;\n"]
    if a["profile"] == "mingw":
        terms.append(COFF)
    builds = []
    for unit, fn, key in [(a, f, "Left"), (b, g, "Right")]:
        detail, _, body = prepare(unit, fn, out.resolve() / key, key)
        terms.append(body)
        builds.append({"build": unit["build"], "source": unit["source"], "input_sha256": unit["input_sha256"],
                       "object_sha256": unit["object_sha256"], "evidence": detail})
    values = builds[0]["evidence"]["values"]
    terms.append(f"""
namespace C::IntProof {{
    theorem both: Convert::Pair(Left::abi, Left::object, Right::object,
        Left::input, Left::spec, Left::selected, {values}, Left::form, Right::form)
    {{
        Convert::Pair::mk(Left::checked, Right::checked)
    }}
}}
""")
    source, wire = out / "comparison.hthr", out / "comparison.k1"
    source.write_text("".join(terms))
    report = check(source, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
    comparison = {"builds": builds, "verification": report, "theorem": "C::IntProof::both",
                  "contract": "C::Convert::Pair::compare", "wire_sha256": sha256(wire.read_bytes())}
    (out / "comparison.json").write_text(json.dumps(comparison, indent=2) + "\n")
    print(name, "same typed source and return value", *(b["evidence"]["form"] for b in builds))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inventory", type=Path)
    cli.add_argument("function")
    cli.add_argument("--against", type=Path, help="prove agreement with this second inventory on the same ABI")
    cli.add_argument("--out", required=True, type=Path, help="a new directory under the Heather root")
    opt = cli.parse_args()
    if Path.cwd() != ROOT or not opt.out.resolve().is_relative_to(ROOT):
        cli.error("run from the Heather root with --out under the root")
    try:
        if opt.against:
            compare(opt.inventory, opt.against, opt.function, opt.out)
        else:
            extend(opt.inventory, opt.function, opt.out)
    except (OSError, ValueError, subprocess.SubprocessError, RuntimeError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
