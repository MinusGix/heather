#!/usr/bin/env python3
"""Compare SQLite 3.55.0 WAL frame prefixes in two configurations and two compilers.

Supply a trusted, pinned directory containing sqlite3.c and sqlite3.h.
The tool compiles and runs software. The optional proof concerns the first
two field writes, not the SQL workload or the rest of the enclosing function.
"""

import argparse
import csv
from pathlib import Path
import subprocess

from check import literal
from k1 import ROOT, check, require
from read import sha256, source_text
from sqlite_build import Build, save
from sqlite_ranges import PUT, measure


def key(row):
    return "_".join(row[k] for k in ("profile", "mode", "driver"))


def source(row, out, which):
    data = (out / row["mode"] / row["driver"] / "unit.i").read_bytes()
    require(sha256(data) == row["expansion_sha256"], "changed expansion")
    record = row["sources"][which]
    part = data[slice(*record["range"])]
    require(sha256(part) == record["sha256"], "changed source slice")
    return part


def module(rows, out):
    # Use the two actual expansions in the *same* theorem. Refl checks
    # the linked byte vector. The Sources proof checks the parsed inputs.
    body = ["import examples::c::sqlite::exercise;", "namespace C::SQLite {"]
    for row in rows:
        tag = key(row)
        driver = row["driver"]
        body += [source_text(tag + "_body", source(row, out, PUT)),
                 source_text(tag + "_calls", source(row, out, "pair")),
                 f"    fn {tag}_input → Contract::Input {{\n"
                 f"        Contract::Input::mk({driver}.types, {driver}.name, Expanded::{tag}_body)\n    }}"]
    for row in rows:
        tag = key(row)
        pair = tag.rsplit("_", 1)[0]
        inputs = f"{pair}_clang_input, {pair}_gcc_input, Expanded::{tag}_calls"
        form = f"C::SQLite::Form::{row['form']}"
        args = f"{inputs}, {form}"
        code = literal(bytes.fromhex(row["bytes"]))
        body += [
            f"    fn {tag}_code → List<Byte> {{ {code} }}",
            f"    fn {tag}_window → Example::Window {{\n"
            f"        Example::Window::mk({row['address']:#x}, {tag}_code)\n    }}",
            f"    theorem {tag}_source: Sources({inputs}) {{ selected }}",
            f"    theorem {tag}_entry: Evidence({args}, {tag}_code) {{\n"
            f"        issue({args}, {tag}_code, {tag}_source, Refl())\n    }}",
            f"    theorem {tag}_all: Example::Test({args}, {tag}_window) {{\n"
            f"        Example::exercise({args}, {tag}_window, {tag}_entry, ⟨Refl(), Refl()⟩)\n    }}",
        ]
    return "\n\n".join(body) + "\n}\n"


def prove(rows, out):
    path = out / "frames.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(module(rows, out))
    result = check(path, wire=wire, seconds=1200, arena_fuel=2_000_000_000)
    result.update({"module_sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())})
    for row in rows:
        row["theorem"] = "C::SQLite::" + key(row) + "_all"
    return result


def table(rows, dest):
    with dest.open("w", newline="") as fp:
        csvfile = csv.writer(fp, lineterminator="\n")
        csvfile.writerow(["target", "configuration", "compiler", "definitions", "same_name", "symbol",
                          "linked_address", "bytes", "instructions", "source_sha256", "entry_bytes", "theorem"])
        for row in rows:
            csvfile.writerow([row["profile"], row["mode"], row["driver"], row["definitions"], row["same_name"],
                              row["symbol"], hex(row["address"]), row["length"], len(row["instructions"]),
                              row["sources"][PUT]["sha256"], row["bytes"], row.get("theorem", "")])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sqlite", type=Path, help="directory containing the pinned amalgamation and header")
    cli.add_argument("--out", required=True, type=Path, help="new output directory")
    cli.add_argument("--windows", action="store_true", help="use MinGW-w64 and run under Wine")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows Clang")
    cli.add_argument("--prove", action="store_true", help="check the four source and machine comparisons together")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    if opt.windows and (not opt.sysroot or not opt.sysroot.is_dir()):
        cli.error("--windows needs --sysroot DIR")
    if opt.sysroot and not opt.windows:
        cli.error("--sysroot is only used with --windows")
    try:
        opt.out.mkdir(parents=True)
        rows = []
        for mode in ("default", "bundle"):
            for compiler in ("gcc", "clang"):
                b = Build(opt, mode, compiler)
                row = measure(b, *b.build())
                rows.append(row)
                save(b.folder / "measurement.json", row)
                print(" ", row["symbol"], hex(row["address"]), row["length"], "entry bytes", flush=True)
        report = {"measurements": rows}
        if opt.prove:
            report["checked"] = prove(rows, opt.out)
        table(rows, opt.out / "frames.csv")
        save(opt.out / "receipt.json", report)
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        if isinstance(exc, subprocess.CalledProcessError) and exc.stdout:
            print(str(exc.stdout)[:2000])
        cli.error(str(exc))


if __name__ == "__main__":
    main()
