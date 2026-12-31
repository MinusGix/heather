#!/usr/bin/env python3
"""Link a frame.py inventory to expanded C flag tests from the same trusted build.

Give a report and a CMake build directory with compile_commands.json. The
inventory only nominates symbols. Each proof reads the actual C fragments,
object tables and code again. Run on trusted source trees and build commands.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

from accessors import ID, observations
from audit import output_file
from compile_commands import Compilation, Unsupported
from footprint import hints
from k1 import ROOT, require
from read import invoke, sha256


FUNCTION = re.compile(rb"\bint\s+(?P<id>" + ID + rb")\s*\(\s*const\s+(?P<ty>" + ID +
                      rb")\s*\*\s*" + ID + rb"\s*\)\s*\{(?P<body>[^{}]*)\}")
MASK = re.compile(rb"->\s*(" + ID + rb")\s*&\s*(" + ID + rb")\b")
ENUM = re.compile(rb"\benum\s*\{[^{}]*\}\s*;")
VALUE = re.compile(rb"\b(" + ID + rb")\s*=\s*(0[xX][0-9A-Fa-f]+|0|[1-9][0-9]*)\b")
CONSTANT = re.compile(rb"\s*return\s+(0|[1-9][0-9]*)\s*;\s*")
BRACES = re.compile(rb'''"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|[{}]''')


def unique(xs, what):
    items = list(xs)
    if len(items) != 1:
        raise Unsupported(f"expected one {what}, found {len(items)}")
    return items[0]


def direct_members(data, first, field, spelling=rb"unsigned\s+int"):
    """Skip nested records, unions and quoted braces in a preprocessed declaration."""
    member = re.compile(rb"\b" + spelling + rb"\s+" + field + rb"\s*;")
    depth = 1
    start = first
    for token in BRACES.finditer(data, first):
        if depth == 1:
            yield from member.finditer(data, start, token.start())
        if token[0] == b"{":
            depth += 1
        elif token[0] == b"}":
            depth -= 1
            if depth == 0:
                return
        start = token.end()
    raise Unsupported("cannot locate end of record")


def select(data, name):
    """Find byte intervals, leaving all spelling and expression checks to Heather."""
    f = unique((m for m in FUNCTION.finditer(data) if m["id"] == name.encode()), "definition")
    masks = MASK.findall(f["body"])
    fixed = CONSTANT.fullmatch(f["body"])
    if not fixed and len(masks) not in (1, 2):
        raise Unsupported("other int result")
    match = rb"\btypedef\s+struct\s+(" + ID + rb")\s+" + f["ty"] + rb"\s*;"
    alias = unique(re.finditer(match, data), "typedef")
    info = {"id": name, "type": f["ty"].decode(), "tag": alias[1].decode()}
    spans = {"decl": alias.span(), "body": f.span()}
    if fixed:
        return {**info, "spans": spans, "constant": int(fixed[1])}

    field = unique({key for key, _ in masks}, "selected field")
    tag = unique(re.finditer(rb"\bstruct\s+" + alias[1] + rb"\s*\{", data), "record")
    member = unique(direct_members(data, tag.end(), field), "unsigned member")
    names = [value for _, value in masks]
    candidates = [(m, dict(VALUE.findall(m[0]))) for m in ENUM.finditer(data)]
    enum, values = unique(((m, vs) for m, vs in candidates if all(n in vs for n in names)), "mask enum")
    spans.update(member=member.span(), constants=enum.span())
    return {**info, "spans": spans, "field": field.decode(), "names": [n.decode() for n in names],
            "masks": [int(values[n], 0) for n in names]}


def probe(dest, unit, expanded, info):
    dest.mkdir()
    ty, name, field = (info[key] for key in ("type", "id", "field"))
    member = f"((({ty} *)0)->{field})"
    query = f"""
_Static_assert((unsigned char)-1 == 255 && sizeof(int) == 4 && sizeof(void *) == 8, "target");
_Static_assert(__builtin_types_compatible_p(__typeof__(&{member}), unsigned int *), "member");
_Static_assert(__builtin_types_compatible_p(__typeof__(&{name}), int (*)(const {ty} *)), "function");
__attribute__((used, aligned(8), section(".hprobe")))
const unsigned long long heather_flag_probe[] = {{
    sizeof({ty}), _Alignof({ty}), __builtin_offsetof({ty}, {field}),
    sizeof({member}), _Alignof(__typeof__({member})),
    _Generic({member}, unsigned int: 2, default: 0), sizeof(unsigned int)
}};
"""
    return observations(dest, unit, expanded, query.encode(), 7)


def plan(row, asm, info):
    """Try a shift, a mask comparison, or a constant. All are proof goals."""
    pc = row["offset"]
    data = bytes.fromhex(row["data"])
    raw, text = [], []
    while pc - row["offset"] < len(data):
        bs, instr = asm[pc]
        raw.append(bs.hex())
        text.append(instr)
        pc += len(bs)
    require("".join(raw) == row["data"], "different disassembly")
    read = row["reads"]
    result = {"start": row["offset"], "instructions": raw, "assembly": text, "read": read}
    if "constant" in info:
        if read:
            raise Unsupported("expected no read for a constant")
        return result
    if not read or read["size"] not in (1, 4):
        raise Unsupported("no byte or unsigned load")
    offset = info["measurements"]["values"][2]
    delta = read["offset"] - offset
    if delta < 0 or delta + read["size"] > 4:
        raise Unsupported("load outside member")
    if len(info["masks"]) == 1:
        shifts = [int(m[1], 16) for s in text if (m := re.fullmatch(r"shr\s+\$(0x[0-9a-f]+),%(?:al|eax)", s))]
        result["shift"] = unique(shifts, "immediate shift")
    elif read["size"] != 4:
        raise Unsupported("two masks on part of a word")
    return result


def commands(build):
    rows = json.loads((build / "compile_commands.json").read_bytes())
    entries = {}
    for i, row in enumerate(rows):
        job = Compilation.from_row(i, row)
        obj = output_file(row, job).resolve()
        entries.setdefault(obj, []).append((job, row))
    return entries


def selected(report, build, names):
    found = {}
    for f in report["files"]:
        obj = Path(f["file"])
        if not obj.is_relative_to(build):
            continue
        for row in f["symbols"]:
            name = row["name"]
            if names and name not in names:
                continue
            require(name not in found, f"two matches for {name} in one build")
            found[name] = (f, row)
    require(found, "no symbols in this build")
    require(not names - found.keys(), f"missing symbols {sorted(names - found.keys())}")
    return found


def collect(report, build, names, out):
    entries = commands(build)
    group = {}
    skipped = {}
    for name, (f, row) in selected(report, build, names).items():
        if row["status"] != "frame checked" or row["features"] or row["writes"]:
            skipped[name] = "outside the checked read-only set"
            continue
        require(re.fullmatch(ID, name.encode("ascii")), "invalid candidate identifier")
        obj = Path(f["file"])
        if obj not in group:
            job, cmd = unique(entries.get(obj, []), "compilation for the object")
            dialect = unique((a[5:] for a in job.cpp if a.startswith("-std=")), "dialect")
            require(not job.cl, "use a GNU-compatible build")
            binary = obj.read_bytes()
            require(sha256(binary) == f["sha256"], "object changed since the frame run")
            expanded = invoke(job.cpp, cwd=job.directory)
            folder = out / ("unit" + str(job.entry))
            unit = {"build": cmd, "entry": job.entry, "preprocess": job.cpp, "std": dialect,
                    "expansion": str(folder / "expanded.i"), "input_sha256": sha256(expanded),
                    "object": str(obj), "object_sha256": sha256(binary), "abi": f["abi"], "functions": []}
            group[obj] = (unit, expanded, folder, hints(obj))
        unit, expanded, folder, asm = group[obj]
        try:
            info = select(expanded, name)
            if not folder.exists():
                folder.mkdir()
                (folder / "expanded.i").write_bytes(expanded)
            info["sha256"] = {k: sha256(expanded[slice(*span)]) for k, span in info["spans"].items()}
            if "constant" not in info:
                info["measurements"] = probe(folder / name, unit, expanded, info)
            info["machine"] = plan(row, asm, info)
            unit["functions"].append(info)
        except Unsupported as e:
            skipped[name] = str(e)
    if names:
        require(not skipped, f"cannot certify the requested set {skipped}")
    units = [u for u, *_ in group.values() if u["functions"]]
    require(units, "no matching flags or constants")
    return units, skipped


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("frames", type=Path, help="frames.json")
    cli.add_argument("build", type=Path, help="one original build directory")
    cli.add_argument("--symbol", action="append", help="require a particular function, repeatable")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--controls", action="store_true", help="also try wrong proofs for a load")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run from the Heather root")
        opt.out.mkdir(parents=True)
        data = opt.frames.read_bytes()
        units, skipped = collect(json.loads(data), opt.build.resolve(), set(opt.symbol or []), opt.out)
        receipt = {"frames_sha256": sha256(data), "units": units, "skipped": skipped}
        path = opt.out / "receipt.json"
        path.write_text(json.dumps(receipt, indent=2) + "\n")
        from flag_proof import prove
        receipt["proof"] = prove(opt.out, units, opt.controls)
        path.write_text(json.dumps(receipt, indent=2) + "\n")
        print("Checked", sum(len(u["functions"]) for u in units), "functions in", len(units), "objects")
    except (RuntimeError, TypeError, ValueError, KeyError, OSError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
