#!/usr/bin/env python3
"""Prove calls to checked scalar functions in a trusted, unstripped ELF or PE executable."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check import literal
from k1 import ROOT, check, heather, require
from linked_image import Image
from read import invoke, sha256
from scalar_pairs import compare
from scalar_select import checked


def call_sites(image, caller, *, jumps=False):
    """Index direct transfers within the named block by their linked destinations."""
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", caller), "expected a plain caller name")
    begin = image.address(caller)
    listing = invoke(["objdump", "-dw", "--disassemble=" + caller, image.path])
    # For PE, objdump can print other symbols after the selected one.
    blocks = re.split(rb"^([0-9a-f]+) <([^>\n]+)>:\s*$", listing, flags=re.M)
    selected, = (body for at, name, body in zip(blocks[1::3], blocks[2::3], blocks[3::3], strict=True)
                 if name == caller.encode() and int(at, 16) == begin)
    calls = {}
    transfer = rb"^\s*([0-9a-f]+):\s+((?:e8|e9)(?:\s+[0-9a-f]{2}){4}|eb\s+[0-9a-f]{2})\s+(call|jmp)q?\s"
    for m in re.finditer(transfer, selected, re.M):
        pc = int(m[1], 16)
        if not jumps and m[3] != b"call":
            continue
        raw = bytes.fromhex(m[2].decode())
        offset, data = image.block(pc, len(raw), b"CODE")
        require(data == raw and (data[0] == 0xe8) == (m[3] == b"call"), "inconsistent transfer bytes")
        dest = pc + len(data) + int.from_bytes(data[1:], "little", signed=True)
        calls.setdefault(dest, []).append(dict(pc=pc, instruction=data.hex(), file_offset=offset))
    return calls


def observe(unit, exe, caller="main", *, jumps=False):
    """Extract measured addresses and bytes. The proof checks decoding and the relative branch."""
    target = "linux" if unit["abi"] == "sysv" else "windows"
    image = Image(exe, target)
    calls = call_sites(image, caller, jumps=jumps)
    sites = []
    for f in unit["functions"]:
        dest = image.address(f["id"])
        expected = bytes.fromhex("".join(f["machine"]["lines"]))
        start, code = image.block(dest, len(expected), b"CODE")
        require(code == expected, "different linked bytes for " + f["id"])
        transfer = "call or jump" if jumps else "call"
        require(dest in calls, f"no direct {transfer} from {caller} to {f['id']}")
        for row in calls[dest]:
            sites.append(dict(**row, name=f["id"], theorem=f["theorem"], dest=dest, body_offset=start, body=code.hex()))
    require(sites, "no checked call sites")
    return dict(**image.identity(), caller=caller, unit=unit["entry"], sites=sites)


def site(i, row):
    entry = row["theorem"].removesuffix("::accepted")
    unit = entry.split("::")[0]
    pc, dest = row["pc"], row["dest"]
    rel = int.from_bytes(bytes.fromhex(row["instruction"])[1:], "little", signed=True) % 2 ** 64
    row["linked"] = f"C::Object::Scalar::Route{i}::linked"
    tail = not row["instruction"].startswith("e8")
    line = "jump(site)" if tail else "Relay::call(site.rel)"
    kind = "Tail" if tail else "Linked"
    equalities = "Refl(), Refl()" if tail else "Refl(), Refl(), Refl()"
    return f"""namespace C::Object::Scalar::Route{i} {{
    fn site → Site {{
        Site::mk({pc}, {dest}, {rel}, {literal(bytes.fromhex(row["instruction"]))}, {literal(bytes.fromhex(row["body"]))})
    }}

    theorem decoded: AsmLine::Right({line}) {{
        (Code::decoded([{line}], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
    }}

    theorem linked: {kind}({unit}::abi, {unit}::object, {entry}::input,
        {entry}::definition, {entry}::features, {entry}::code, site)
    {{
        {kind}::mk({entry}::accepted, decoded, {equalities})
    }}
}}"""


def prove(folder, rows, out, source, pair):
    text = (folder / "proof.hthr").read_text()
    sites = [s for row in rows for s in row["sites"]]
    require(sites, "no measured sites")
    path = out / "calls.hthr"
    wire = out / "calls.k1"
    parts = ["import examples::c::scalar::site;", text, *(site(i, s) for i, s in enumerate(sites))]
    if pair:
        parts[0] = "import examples::c::scalar::pair;"
        comparisons, pairs, condition = compare(folder, source, sites)
        parts.extend(comparisons)
    path.write_text("\n\n".join(parts) + "\n")
    heather("fmt", "--write", "--quiet", path, seconds=600)
    proof = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    proof.update(certificate_sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()))
    tails = sum(s.get("transfer") == "tail" for s in sites)
    print(len(sites) - tails, "direct calls and", tails, "tail jumps through return in", len(rows), "links")
    result = dict(receipt_sha256=source, images=rows, proof=proof)
    if pair:
        result["replacements"] = pairs
        if condition:
            result["condition"] = condition
            print("Conditional replacements only. The caller must satisfy", condition["predicate"]["function"])
        print(len(pairs), "linked replacement directions across these sites")
    return result


def load(folder):
    data = (folder / "receipt.json").read_bytes()
    record = json.loads(data)
    checked(folder, record)
    units = {u["entry"]: u for u in record["units"]}
    require(len(units) == len(record["units"]), "duplicate build identifier")
    return units, sha256(data)


def check_links(folder, rows, out, source, *, pair=False):
    record = prove(folder, rows, out, source, pair)
    (out / "calls.json").write_text(json.dumps(record, indent=2) + "\n")
    return record


def check_images(folder, images, caller, out, *, pair=True):
    units, source = load(folder)
    rows = [observe(units[key], Path(path), caller, jumps=pair) for key, path in images]
    out.mkdir(parents=True)
    return check_links(folder, rows, out, source, pair=pair)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="output of scalar.py")
    cli.add_argument("--image", nargs=2, metavar=("UNIT", "PATH"), required=True, action="append",
                     help="entry identifier from the receipt and the executable, repeat to check more calls")
    cli.add_argument("--caller", default="main", help="symbol from which to take direct calls")
    cli.add_argument("--compare", action="store_true",
                     help="also check direct tail jumps, map the sites and check substitutions, supply every unit")
    cli.add_argument("--out", required=True, type=Path, help="new directory for proofs")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        check_images(opt.folder, opt.image, opt.caller, opt.out, pair=opt.compare)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
