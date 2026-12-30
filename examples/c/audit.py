#!/usr/bin/env python3
"""Inventory trusted POSIX compilation databases and their objects, one row per C definition."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import subprocess

from compile_commands import Compilation, Unsupported, profile
from read import Reader, invoke, sha256, translation_unit


def output_file(row, job):
    # Older versions of CMake omit the optional output field. Keep the
    # source of this name explicit. A guessed path could select a stale file.
    paths = {job.directory / arg for flag, arg in zip(job.argv, job.argv[1:]) if flag == "-o"}
    if row.get("output"):
        paths.add(job.directory / row["output"])
    if len(paths) != 1:
        raise Unsupported("no unique object output")
    return paths.pop()


def symbols(path):
    # This is a census only. A positive match does not discharge a premise
    # about the contents of the file, relocation, or runtime resolution.
    if not path.is_file():
        raise Unsupported("no object file on disk")
    dump = invoke(["nm", "--defined-only", "-S", "-P", str(path)]).decode()
    found = {}
    for line in dump.splitlines():
        fields = line.split()
        if len(fields) >= 3 and fields[1] in ("T", "t"):
            name, kind, addr, *size = fields
            if name in found:
                raise Unsupported(f"ambiguous text symbol {name}")
            found[name] = {"binding": kind, "offset": int(addr, 16),
                           "size": int(size[0], 16) if size else None}
    return found


def inventory(database, label, on_unit=None, *, driver=None):
    """Retain every entry, including unparsed translation units and missing objects."""
    database = database.resolve()
    rows = json.loads(database.read_bytes())
    if not isinstance(rows, list):
        raise Unsupported("expected a compilation database (JSON array)")
    for i, row in enumerate(rows):
        unit = {"database": str(database), "group": label, "entry": i, "source": "", "definitions": []}
        try:
            path = Compilation.source(i, row)
            unit["source"] = str(path)
            job = Compilation.from_row(i, row, driver=driver)
            target, std = profile(invoke(job.probe, b"", job.directory))
            unit["profile"] = target
            tree, expanded = translation_unit(path, target, std, receipt=unit, build=job)
            unit["definitions"] = Reader(tree, target).inventory(expanded)
        except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
            unit["unparsed"] = str(exc)
            unit["record"] = row
            yield unit
            continue
        try:
            obj = output_file(row, job)
            unit["object"] = str(obj)
            table = symbols(obj)
            unit["object_sha256"] = sha256(obj.read_bytes())
            for record in unit["definitions"]:
                record["symbol"] = table.pop(record["function"], None)
            unit["other_text_symbols"] = table
        except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
            unit["unavailable"] = str(exc)
        if on_unit:
            on_unit(unit, tree, expanded)
        yield unit


def status(fn):
    if "certificate" in fn:
        return fn["certificate"]["kind"]
    if "mode" in fn:
        return fn["mode"] + " candidate"
    if "outside" in fn:
        return "outside fragment"
    return "graph only"


def report(out, units):
    out.mkdir(parents=True, exist_ok=True)
    (out / "inventory.json").write_text(json.dumps(units, indent=2) + "\n")
    counts = {}
    with (out / "functions.csv").open("w", newline="") as fp:
        table = csv.writer(fp)
        table.writerow(["build", "entry", "file", "function", "same_name", "bytes", "status", "detail"])
        for u in units:
            group = u["group"]
            c = counts.setdefault(group, Counter())
            c["units"] += 1
            key = [group, u["entry"], Path(u["source"]).name]
            if "unparsed" in u:
                c["unparsed"] += 1
                table.writerow([*key, "", "", "", "unparsed unit", u["unparsed"]])
            if "unavailable" in u:
                c["unavailable"] += 1
            for fn in u["definitions"]:
                c["definitions"] += 1
                c["graph"] += "graph_sha256" in fn
                c["same"] += bool(fn.get("symbol"))
                c["checked"] += "certificate" in fn
                match = "unknown" if "unavailable" in u else "yes" if fn["symbol"] else "no"
                detail = fn.get("certificate", {}).get("theorem", fn.get("outside", ""))
                if "mode" in fn and "certificate" not in fn:
                    detail = "Try read.py --" + fn["mode"]
                table.writerow([*key, fn["function"], match, (fn.get("symbol") or {}).get("size"),
                                status(fn), detail or u.get("unavailable", "")])
    lines = [
        "# C function inventory", "",
        "| Build | Units | Unparsed | Object unavailable | Definitions | Same name | Graphs | Proved |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for name, c in counts.items():
        numbers = [c[k] for k in ("units", "unparsed", "unavailable", "definitions", "same", "graph", "checked")]
        lines.append("| " + " | ".join([name, *map(str, numbers)]) + " |")
    lines.extend([
        "", "Definitions count once per build entry. Unparsed units have unknown coverage.",
        "Same name counts a text symbol in the corresponding object. An absent name",
        "alone cannot distinguish inlining, removal or renaming. Graphs count imports",
        "before proof checking in the unsigned reader. The record reader is separate.",
        "Proved counts successful object certificates from either reader, including",
        "the conditions on loaded bytes and any resolved jump shown in the proof.",
        "", "See [functions.csv](functions.csv) for each decision and [inventory.json](inventory.json)",
        "for arguments, offsets, hashes, unparsed inputs and any extra text symbols.",
    ])
    (out / "README.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[2:4 + len(counts)]), flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("databases", type=Path, nargs="+", help="compile_commands.json for each build")
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    opt.out.mkdir(parents=True)
    units = []
    for i, db in enumerate(opt.databases):
        units.extend(inventory(db, f"{i + 1} {db.resolve().parent.name}"))
    report(opt.out, units)


if __name__ == "__main__":
    main()
