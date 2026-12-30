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

from k1 import HERE, require
from linked_image import Image, listing
from read import sha256
from registration import client_source
from resize import module, registration, source, tag
from resize_build import FILES, INSTALL, SOURCE, binding, symbols


def proof(folder, name, text, record):
    path = folder / (name + ".hthr")
    require(path.read_text() == text and sha256(path.read_bytes()) == record["module_sha256"],
            f"{name} inputs changed")
    require(sha256(path.with_suffix(".k1").read_bytes()) == record["wire_sha256"], f"{name} replay file changed")
    arena = record["arena"]
    require(record["declarations"] > 0 and arena["entries"] > 0 and
            not any([record["axioms"], arena["axioms"], arena["unfinished"], arena["dependent"]]),
            f"incomplete {name} proof")
    return arena["entries"]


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
    display = re.sub(r'(?m)^#\s*\d+\s+"[^"]+".*\n', "", text)
    return dict(trials(dest, row), target=row["profile"], driver=row["driver"], code=code,
                before=row["handler"], after=row["replacement"], slot=row["address"], binding=z["slot"],
                symbols=row["symbols"], entries=entries, digest=row["binary"]["sha256"],
                setter=display, client=client_source(dest, row).decode("ascii"),
                theorem=f"C::Install::Machine::{tag(row)}_switch")


def load(folder, target):
    result = json.loads((folder / "receipt.json").read_bytes())
    rows = result["rows"]
    require([(r["profile"], r["driver"]) for r in rows] == [(target, "gcc"), (target, "clang")],
            "expected one GCC and one Clang build for this target")
    proof(folder, "observed", module(rows, folder, False), result["source"])
    proof(folder, "dispatch", module(rows, folder, True), result["machine"])
    entries = proof(folder, "registration", registration(rows, folder), result["registration"])
    return [measurements(folder, row, entries) for row in rows]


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


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path)
    cli.add_argument("windows", type=Path)
    cli.add_argument("--out", required=True, type=Path)
    opt = cli.parse_args()
    try:
        rows = load(opt.linux, "linux") + load(opt.windows, "mingw")
        save(rows, opt.out)
        print("Compared 4 linked programs, 64 registrations and 80 resize trials. See", opt.out / "index.html")
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
