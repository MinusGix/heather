#!/usr/bin/env python3
"""Link the Linux uv__free proofs through the PLT into the host glibc getter.

Use a trusted, native x86-64 glibc and trusted resize.py --prove output.
The probes execute only the new C probe, never a client from the receipt.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

import errno_attributes as controls
from check import literal
from compile_commands import program
from errno_proof import measure
from k1 import HERE, ROOT, require
from linked_image import Image
from read import invoke, sha256
from resize import proof, prove, restore, tag
from resize_build import SOURCE, symbols

PROBE = HERE / "tls" / "probe.c"


def symbol(table, section, name):
    hits = [c for line in table if len(c := line.split()) == 7 and c[3] == section and c[-1] == name]
    require(len(hits) == 1, f"expected one {name!r} symbol")
    return hits[0]


def data_slot(image, cell):
    sections = [flags for low, high, _, flags in image.sections if low <= cell and cell + 8 <= high]
    require(len(sections) == 1 and {b"ALLOC", b"LOAD", b"DATA"} <= sections[0] and cell % 8 == 0,
            "expected one aligned loaded data slot")


def library(path):
    image = Image(path, "linux")
    table = invoke(["objdump", "-T", image.path]).splitlines()
    fn = symbol(table, b".text", b"__errno_location")
    err = symbol(table, b".tbss", b"errno")
    require(fn[2] == b"DF" and fn[-2] == b"GLIBC_2.2.5" and int(fn[4], 16) == 17 and int(err[4], 16) == 4,
            "unsupported glibc getter or errno size")
    entry = int(fn[0], 16)
    offset, raw = image.block(entry, 17, b"CODE")
    delta = int.from_bytes(raw[3:7], "little", signed=True)
    cell = entry + 7 + delta
    data_slot(image, cell)
    tls = invoke(["readelf", "-rW", image.path]).splitlines()
    hits = [c for line in tls if len(c := line.split()) == 4 and c[2] == b"R_X86_64_TPOFF64"
            and int(c[0], 16) == cell]
    require(len(hits) == 1 and int(hits[0][1], 16) >> 32 == 0 and int(hits[0][3], 16) == int(err[0], 16),
            "expected the local errno TLS relocation")
    return {"binary": image.identity(), "entry": entry, "cell": cell, "offset": offset, "bytes": raw.hex(),
            "delta": delta, "relocation": b" ".join(hits[0]).decode("ascii"), "symbol": b" ".join(err).decode("ascii")}


def client(folder, row):
    dest = folder / row["driver"]
    image = Image(dest / "client", "linux")
    require(row["source_sha256"] == SOURCE and row["profile"] == "linux", "unexpected source or target")
    require(symbols(image) == (row["address"], row["symbols"]), "changed allocator symbols")
    require(measure(dest, row, image) == row["free"], "changed wrapper measurement")
    return jump(image, row["free"]["getter"])


def jump(image, entry):
    off, data = image.block(entry, 6, b"CODE")
    rel = int.from_bytes(data[2:], "little", signed=True)
    got = entry + 6 + rel
    data_slot(image, got)
    table = invoke(["objdump", "-R", image.path]).splitlines()
    hits = [int(c[0], 16) for line in table if len(c := line.split()) == 3
            and c[1:] == [b"R_X86_64_JUMP_SLOT", b"__errno_location@GLIBC_2.2.5"]]
    require(hits == [got], "unexpected __errno_location relocation")
    return {"binary": image.identity(), "entry": entry, "offset": off, "bytes": data.hex(), "delta": rel, "got": got}


def observations(report, lib):
    lines = report.decode("utf-8").splitlines()
    require(len(lines) == 6 and Path(lines[0]).resolve() == Path(lib["binary"]["image"]),
            "runtime and measured libc differ")
    require(sha256(Path(lines[0]).read_bytes()) == lib["binary"]["sha256"], "changed runtime library")
    name, word = lines[1].split()
    require(name == "displacement" and lines[2:] == [f"thread {i} value {100+i}" for i in range(4)],
            "unexpected thread observations")
    return lines[2:], int(word, 16)


def probe(cc, out, lib):
    exe = out / "probe"
    command = list(map(str, [cc, "-O2", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-pie", "-fno-plt",
                             f"-DGETTER_VA={lib['entry']:#x}", f"-DOFFSET_VA={lib['cell']:#x}",
                             PROBE, "-o", exe, "-ldl", "-pthread"]))
    invoke(command)
    report = invoke([exe])
    observed, displacement = observations(report, lib)
    (out / "probe.txt").write_bytes(report)
    return {"command": command, "source_sha256": sha256(PROBE.read_bytes()), "probe_sha256": sha256(exe.read_bytes()),
            "observed": observed, "displacement": displacement, "transcript_sha256": sha256(report)}


def mapping(key, source, delta):
    name = f"{key}_mapping"
    bound = "le_of_leb(Refl())"
    apart = f"Range::apart(_, _, {bound}, {bound})"
    known = f"⟨⟨{apart}, {apart}⟩, {apart}, Refl()⟩"
    fields = ",\n            ".join([known] * 4)
    return [
        f"    fn {name} → Example::Mapping {{\n"
        f"        Example::Mapping::mk(Errno::Observed::{key}_load, {key}_plt, glibc, bv({delta:#x}, 64))\n    }}",
        f"    theorem {key}_placed: Example::Placed({name}) {{\n"
        f"        ⟨Refl(), Refl(), Refl(), {bound}, {bound}, {bound}, Refl(),\n            {fields}⟩\n    }}",
        f"    theorem {key}_exercise: Example::Test({name}) {{\n"
        f"        Example::exercise(Resize::Library::{source}, {name}, {key}_connected, {key}_placed)\n    }}",
    ]


def module(folder, rows, clients, lib, probes, cases=None):
    raw = literal(bytes.fromhex(lib["bytes"]))
    decode = "Refl(), λ _ _ => Refl(), λ _ _ => Refl()"
    text = restore(rows, folder) if cases is None else controls.module(folder, rows, cases)
    body = ["import examples::c::tls::exercise;", text, "namespace C::TLS::Observed {",
            f"    fn glibc → Routine {{ Routine::mk({lib['entry']:#x}, {lib['cell']:#x}, "
            f"{lib['delta'] % 2**64:#x}, {raw}) }}",
            f"    theorem verified: Measured(glibc) {{\n"
            f"        ⟨Refl(), Code::decoded(code(glibc.delta), {decode}), Refl()⟩\n    }}"]
    for key, link in clients.items():
        source = key.removesuffix("_edited")
        driver = source.removeprefix("linux_")
        code = literal(bytes.fromhex(link["bytes"]))
        plt = f"{key}_plt"
        jump = f"Install::Zeroed::indirect({plt}.delta)"
        prefix = f"Errno::Observed::{key}"
        args = f"Resize::Library::{source}, {prefix}_form, {prefix}_site, {plt}, glibc"
        body += [
            f"    fn {plt} → PLT {{ PLT::mk({link['entry']:#x}, {link['got']:#x}, "
            f"{link['delta'] % 2**64:#x}, {code}) }}",
            f"    theorem {key}_jump: Linked({plt}) {{\n"
            f"        ⟨Refl(), Code::decoded([{jump}], {decode}).fst, Refl()⟩\n    }}",
            f"    theorem {key}_connected: Certificate({args}) {{\n"
            f"        issue({args},\n            {prefix}_restore, Refl(), Refl(), {key}_jump, verified)\n    }}",
        ]
        body += mapping(key, source, probes[driver]["displacement"])
    return "\n\n".join(body) + "\n}\n"


def inputs(folder, rows, attributes):
    clients = {tag(row): client(folder, row) for row in rows}
    if attributes is None:
        return clients, None
    cases, _ = controls.verify(folder, rows, attributes)
    for row in rows:
        key = tag(row)
        changed = cases[key]["changed"]
        image = Image(attributes / key / "changed" / "client", "linux")
        require(image.identity() == changed["binary"], "changed Linux control")
        clients[key + "_edited"] = jump(image, changed["getter"])
    return clients, cases


def verify(folder, rows, out, attributes):
    result = json.loads((out / "receipt.json").read_bytes())
    clients, cases = inputs(folder, rows, attributes)
    require(clients == result["clients"], "changed PLT target or client")
    lib = result["library"]
    path = Path(lib["binary"]["image"])
    require(library(path) == lib, "changed libc")
    probes = result["probes"]
    for driver in ("gcc", "clang"):
        dest = out / driver
        p = probes[driver]
        require(sha256(PROBE.read_bytes()) == p["source_sha256"]
                and sha256((dest / "probe").read_bytes()) == p["probe_sha256"], "changed TLS probe")
        data = (dest / "probe.txt").read_bytes()
        require(sha256(data) == p["transcript_sha256"] and observations(data, lib) == (p["observed"], p["displacement"]),
                "changed TLS observations")
    count = proof(out, "connected", module(folder, rows, clients, lib, probes, cases), result["proof"])
    return result, count


def run(folder, out, attributes=None):
    result = json.loads((folder / "receipt.json").read_bytes())
    rows = result["rows"]
    require([(r["profile"], r["driver"]) for r in rows] == [("linux", "gcc"), ("linux", "clang")],
            "expected a Linux resize.py build with both drivers")
    proof(folder, "restore", restore(rows, folder), result["restore"])
    clients, cases = inputs(folder, rows, attributes)
    gcc, clang = program("GCC", "gcc"), program("CLANG", "clang")
    lib = library(Path(invoke([gcc, "-print-file-name=libc.so.6"]).decode().strip()))
    out.mkdir(parents=True)
    probes = {}
    for name, cc in (("gcc", gcc), ("clang", clang)):
        (out / name).mkdir()
        probes[name] = probe(cc, out / name, lib)
        print(name, "four simultaneous threads, offset word", hex(probes[name]["displacement"]), flush=True)
    checked = prove(out, "connected", module(folder, rows, clients, lib, probes, cases))
    report = {"clients": clients, "library": lib, "version": os.confstr("CS_GNU_LIBC_VERSION"),
              "probes": probes, "proof": checked}
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path, help="Linux resize.py --prove output")
    cli.add_argument("--attributes", type=Path, help="also use both Linux errno_attributes.py --prove controls")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        run(opt.linux, opt.out, opt.attributes)
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
