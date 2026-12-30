"""Build a self-contained comparison from trusted resize.py --prove outputs.

Recheck the binary ranges, transcripts and proof inputs before displaying
the recorded results. Use resize.py to check the proofs themselves.
"""

import argparse
import csv
import json
import re
from pathlib import Path
import subprocess

import errno_attributes as attributes
import errno_linux
from errno_proof import measure
from k1 import HERE, require
from linked_image import Image, listing
from read import sha256
from registration import client_source
from resize import module, proof, registration, restore, source, tag
from resize_build import FILES, INSTALL, SOURCE, binding, symbols


def trials(folder, row):
    data = (folder / "trials.txt").read_bytes()
    require(sha256(data) == row["trials_sha256"], "changed transcript")
    switches, sizes = {}, {}
    for line in data.decode("ascii").splitlines():
        op, arg, size, result, trace, state = line.split()
        if op == "switch":
            require(arg not in switches, "duplicate switch")
            switches[arg] = [int(size), int(result), trace, state]
        else:
            key = "/".join([op, arg, size, result])
            require(key not in sizes and state in ("live=0", "live=1"), "invalid trial")
            sizes[key] = [trace, int(state[-1])]
    code = -4071 if row["profile"] == "mingw" else -22
    expected = {str(i): [code, 8, "M", "null"] for i in range(1, 16)}
    expected["0"] = [0, 17, "-", "zeroed"]
    require(switches == expected, "unexpected registration trials")
    actions = ("0/zero", "16/failure", "3/success", "8/success", "16/success")
    cases = {f"{op}/{arg}/{a}" for op in ("realloc", "reallocf") for arg in ("null", "old") for a in actions}
    require(set(sizes) == cases, "incomplete set of resize trials")
    return {"switches": switches, "sizes": sizes}


def block(image, name, addr, offset, code):
    raw = bytes.fromhex(code)
    require(image.address(name) == addr and image.block(addr, len(raw), b"CODE") == (offset, raw),
            f"changed image range for {name}")
    return {"name": name, "address": addr, "listing": listing(image.path, addr, raw)}


def listing_block(name, reading):
    return {"name": name, "address": reading["entry"],
            "listing": listing(Path(reading["binary"]["image"]), reading["entry"], bytes.fromhex(reading["bytes"]))}


def wrapper(folder, row, entries, controls, tls):
    target = row["profile"]
    driver = row["driver"]
    windows = target == "mingw"
    dest = folder / driver
    key = tag(row)
    image = Image(dest / ("client.exe" if windows else "client"), target)
    check = measure(dest, row, image)
    require(check == row["free"], "changed errno measurement")
    original = attributes.linked(image.path, target, driver, False)
    attributes.check_original(row, original)
    versions = [("original", check["declaration"], original, entries)]
    if controls:
        cases, count = controls
        versions.append(("edited", cases[key]["edited"], cases[key]["changed"], count))
    text = source(folder, row, "uv__free").decode("ascii")
    records = {"definition": clean(text)}
    for label, decl, reading, count in versions:
        stem = key + ("_edited" if label == "edited" else "")
        code = [listing_block("uv__free", reading)]
        twice = len(reading["calls"]) == 3
        require(twice == (windows == (label == "original")), "unexpected getter count")
        record = {"declaration": decl, "calls": reading["calls"], "entry": reading["entry"],
                  "definition": sha256(source(folder, row, "uv__free")),
                  "target": reading["getter"], "table": reading["address"], "release": reading["handler"],
                  "digest": reading["binary"]["sha256"], "code": code, "bytes": len(bytes.fromhex(reading["bytes"])),
                  "theorem": f"C::Errno::Observed::{stem}_restore", "entries": count}
        if controls:
            record.update(choice=f"C::Errno::Observed::{stem}_choice", controlEntries=controls[1])
        if tls:
            result, checks = tls
            link = result["clients"][stem]
            libc = result["library"]
            require(link["entry"] == reading["getter"] and link["binary"] == reading["binary"], "PLT mismatch")
            code += [listing_block("__errno_location@plt", link), listing_block("__errno_location", libc)]
            probe = result["probes"][driver]
            delta = int.from_bytes(probe["displacement"].to_bytes(8, "little"), "little", signed=True)
            require(abs(delta) < 2**53, "thread displacement does not fit this display")
            record.update(tls=dict(theorem=f"C::TLS::Observed::{stem}_connected", entries=checks,
                                   libc=libc["binary"]["sha256"], cell=libc["cell"], got=link["got"],
                                   offset=delta, observed=probe["observed"], version=result["version"]))
        records[label] = record
    return records


def clean(text):
    return re.sub(r'(?m)^#\s*\d+\s+"[^"]+".*\n', "", text)


def measurements(folder, row, entries):
    dest = folder.resolve() / row["driver"]
    windows = row["profile"] == "mingw"
    image = Image(dest / ("client.exe" if windows else "client"), row["profile"])
    require(image.identity()["sha256"] == row["binary"]["sha256"], "changed executable")
    require(row["source_sha256"] == SOURCE and sha256((FILES / "client.c").read_bytes()) == row["client_sha256"],
            "different libuv or client")
    require(sha256((dest / "measured.o").read_bytes()) == row["probe"]["object_sha256"]
            and (dest / "null.bin").read_bytes() == bytes.fromhex(row["probe"]["nulls"]) == bytes(32),
            "different target probe")
    require(symbols(image) == (row["address"], row["symbols"]), "different allocator symbols")
    require(image.address("allocate") == row["handler"], "different original callback")
    z, s = row["zeroed"], row["setter"]
    binding(image, z["slot"], windows)
    code = [
        block(image, INSTALL, s["entry"], s["offset"], s["bytes"]),
        block(image, "uv__malloc", row["entry"], row["offset"], row["bytes"]),
        block(image, "zeroed", row["replacement"], z["offset"], z["bytes"]),
        block(image, "calloc" if windows else "calloc@plt", z["landing"], z["stub_offset"], z["stub"]),
    ]
    # GCC inserts location markers with absolute build paths. Omit
    # them in the display only. The proof inputs keep the full text.
    text = source(folder, row, INSTALL).decode("ascii")
    display = clean(text)
    return dict(trials(dest, row), target=row["profile"], driver=row["driver"], code=code,
                before=row["handler"], after=row["replacement"], slot=row["address"], binding=z["slot"],
                symbols=row["symbols"], entries=entries, digest=row["binary"]["sha256"],
                setter=display, client=client_source(dest, row).decode("ascii"),
                theorem=f"C::Install::Machine::{tag(row)}_switch")


def load(folder, target, edits=None, glibc=None):
    result = json.loads((folder / "receipt.json").read_bytes())
    rows = result["rows"]
    require([(r["profile"], r["driver"]) for r in rows] == [(target, "gcc"), (target, "clang")],
            "expected one GCC and one Clang build for this target")
    proof(folder, "observed", module(rows, folder, False), result["source"])
    proof(folder, "dispatch", module(rows, folder, True), result["machine"])
    entries = proof(folder, "registration", registration(rows, folder), result["registration"])
    checked = proof(folder, "restore", restore(rows, folder), result["restore"])
    controls = attributes.verify(folder, rows, edits) if edits else None
    tls = errno_linux.verify(folder, rows, glibc, edits) if target == "linux" and glibc else None
    return [dict(measurements(folder, row, entries), error=wrapper(folder, row, checked, controls, tls))
            for row in rows]


def save(rows, out):
    payload = json.dumps(rows, separators=(",", ":")).replace("<", r"\u003c")
    template = (HERE / "resize_report.html").read_text()
    require(template.count("/*CASES*/[]") == 1, "missing data slot")
    out.mkdir(parents=True)
    (out / "index.html").write_text(template.replace("/*CASES*/[]", payload))
    with (out / "calls.csv").open("w", newline="") as stream:
        cw = csv.writer(stream, lineterminator="\n")
        cw.writerow(["target", "driver", "symbol", "entry", "code", "table", "calloc_import", "image_sha256",
                     "theorem", "arena_entries"])
        for item in rows:
            for code in item["code"]:
                raw = "".join(i["hex"].replace(" ", "") for i in code["listing"])
                cw.writerow([item["target"], item["driver"], code["name"], hex(code["address"]), raw,
                             hex(item["slot"]), hex(item["binding"]), item["digest"], item["theorem"], item["entries"]])
    with (out / "errno.csv").open("w", newline="") as stream:
        cw = csv.writer(stream, lineterminator="\n")
        cw.writerow(["target", "driver", "declaration", "has_const", "getter_calls", "free_entry",
                     "free_code", "getter_plt_or_iat", "table_free_slot", "release", "function_sha256",
                     "image_sha256", "theorem", "arena_entries", "choice", "linux_binding"])
        for row in rows:
            for label in ("original", "edited"):
                case = row["error"].get(label)
                if case:
                    raw = "".join(i["hex"].replace(" ", "") for i in case["code"][0]["listing"])
                    cw.writerow([row["target"], row["driver"], label, int("__const__" in case["declaration"]),
                                 len(case["calls"]) - 1, hex(case["entry"]), raw, hex(case["target"]),
                                 hex(case["table"] + 24), hex(case["release"]), case["definition"], case["digest"],
                                 case["theorem"], case["entries"], case.get("choice"), case.get("tls", {}).get("theorem")])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path)
    cli.add_argument("windows", type=Path)
    cli.add_argument("--attributes", type=Path, help="both platforms from errno_attributes.py --prove")
    cli.add_argument("--tls", type=Path, help="Linux errno_linux.py using the same selection of controls")
    cli.add_argument("--out", required=True, type=Path)
    opt = cli.parse_args()
    try:
        rows = load(opt.linux, "linux", opt.attributes, opt.tls) + load(opt.windows, "mingw", opt.attributes)
        save(rows, opt.out)
        print("Compared 4 linked programs, 64 registrations and 80 resize trials. See", opt.out / "index.html")
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
