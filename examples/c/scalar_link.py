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
from scalar_select import checked


def call_sites(image, caller):
    """Index direct near calls by their resolved linked destinations."""
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", caller), "expected a plain caller name")
    image.address(caller)
    listing = invoke(["objdump", "-dw", "--disassemble=" + caller, image.path])
    calls = {}
    for m in re.finditer(rb"^\s*([0-9a-f]+):\s+e8(?:\s+[0-9a-f]{2}){4}\s+callq?\s", listing, re.M):
        pc = int(m[1], 16)
        offset, data = image.block(pc, 5, b"CODE")
        require(data[0] == 0xe8, "expected near call")
        dest = pc + 5 + int.from_bytes(data[1:], "little", signed=True)
        calls.setdefault(dest, []).append(dict(pc=pc, instruction=data.hex(), file_offset=offset))
    return calls


def observe(unit, exe, caller="main"):
    """Extract measured addresses and bytes. The proof checks decoding and the relative branch."""
    target = "linux" if unit["abi"] == "sysv" else "windows"
    image = Image(exe, target)
    calls = call_sites(image, caller)
    sites = []
    for f in unit["functions"]:
        dest = image.address(f["id"])
        expected = bytes.fromhex("".join(f["machine"]["lines"]))
        start, code = image.block(dest, len(expected), b"CODE")
        require(code == expected, "different linked bytes for " + f["id"])
        require(dest in calls, f"no direct call from {caller} to {f['id']}")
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
    return f"""namespace C::Object::Scalar::Route{i} {{
    fn site → Site {{
        Site::mk({pc}, {dest}, {rel}, {literal(bytes.fromhex(row["instruction"]))}, {literal(bytes.fromhex(row["body"]))})
    }}

    theorem decoded: AsmLine::Right(Relay::call(site.rel)) {{
        (Code::decoded([Relay::call(site.rel)], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
    }}

    theorem linked: Linked({unit}::abi, {unit}::object, {entry}::input,
        {entry}::definition, {entry}::features, {entry}::code, site)
    {{
        Linked::mk({entry}::accepted, decoded, Refl(), Refl(), Refl())
    }}
}}"""


def prove(folder, rows, out):
    text = (folder / "proof.hthr").read_text()
    sites = [s for row in rows for s in row["sites"]]
    require(sites, "no measured sites")
    path = out / "calls.hthr"
    wire = out / "calls.k1"
    parts = ["import examples::c::scalar::site;", text, *(site(i, s) for i, s in enumerate(sites))]
    path.write_text("\n\n".join(parts) + "\n")
    heather("fmt", "--write", "--quiet", path, seconds=600)
    proof = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    proof.update(certificate_sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()))
    print(len(sites), "direct calls through return in", len(rows), "links")
    return proof


def load(folder):
    data = (folder / "receipt.json").read_bytes()
    record = json.loads(data)
    checked(folder, record)
    units = {u["entry"]: u for u in record["units"]}
    require(len(units) == len(record["units"]), "duplicate build identifier")
    return units, sha256(data)


def check_links(folder, rows, out, source):
    proof = prove(folder, rows, out)
    record = dict(receipt_sha256=source, images=rows, proof=proof)
    (out / "calls.json").write_text(json.dumps(record, indent=2) + "\n")
    return record


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="output of scalar.py")
    cli.add_argument("--image", nargs=2, metavar=("UNIT", "PATH"), required=True, action="append",
                     help="entry identifier from the receipt and the executable, repeat to check more calls")
    cli.add_argument("--caller", default="main", help="symbol from which to take direct calls")
    cli.add_argument("--out", required=True, type=Path, help="new directory for proofs")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        units, source = load(opt.folder)
        rows = [observe(units[key], Path(path), opt.caller) for key, path in opt.image]
        opt.out.mkdir(parents=True)
        check_links(opt.folder, rows, opt.out, source)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
