#!/usr/bin/env python3
"""Inventory trusted POSIX compilation databases and their objects, one row per C definition."""

import argparse
from collections import Counter
from contextlib import nullcontext
import csv
import json
from pathlib import Path
import subprocess
import tempfile

from compile_commands import Compilation, Unsupported, profile
from read import Reader, invoke, sha256, translation_unit


def output_file(row, job):
    # Older versions of CMake omit the optional output field. Keep the
    # source of this name explicit. A guessed path could select a stale file.
    paths = {job.directory / arg for flag, arg in zip(job.argv, job.argv[1:]) if flag == "-o"}
    if job.cl and job.cl.output:
        paths.add(job.directory / job.cl.output)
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


def inventory(database, label, on_unit=None, *, driver=None, gcc_info=False, check_clang=False,
              build_warnings=False):
    """Retain every entry, including unparsed translation units and missing objects."""
    database = database.resolve()
    rows = json.loads(database.read_bytes())
    if not isinstance(rows, list):
        raise Unsupported("expected a compilation database (JSON array)")
    for i, row in enumerate(rows):
        # A single Windows translation unit can have a 300 MB JSON AST.
        tree = expanded = None
        unit = {"database": str(database), "group": label, "entry": i, "source": "", "definitions": []}
        try:
            path = Compilation.source(i, row)
            unit["source"] = str(path)
            job = Compilation.from_row(i, row, driver=driver)
            target, std = profile(invoke(job.probe, b"", job.directory))
            unit["profile"] = target
            if gcc_info:
                from gcc_info import catalogue
                expanded = catalogue(path, job, target, std, unit, check_clang)
            else:
                # A project-specific callback can inspect arbitrary Clang
                # nodes. An inventory alone needs only a declaration index.
                with (nullcontext() if on_unit else tempfile.TemporaryFile()) as dump:
                    tree, expanded = translation_unit(path, target, std, receipt=unit, build=job,
                                                      build_warnings=build_warnings, dump=dump)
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
    if "attempt" in fn:
        return "unchecked" if "unchecked" in fn["attempt"] else "outside " + fn["attempt"]["rule"] + " rule"
    if "gcc" in fn:
        return "GCC declaration only"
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
                c["graph"] += "graph_sha256" in fn or "graph_sha256" in fn.get("attempt", {})
                c["same"] += bool(fn.get("symbol"))
                c["checked"] += "certificate" in fn
                match = "unknown" if "unavailable" in u else "yes" if fn["symbol"] else "no"
                detail = fn.get("certificate", {}).get("theorem", fn.get("outside", ""))
                if "gcc" in fn and "certificate" not in fn:
                    detail = f"line {fn['gcc']['line']}  {fn['gcc']['prototype']}"
                if "mode" in fn and "certificate" not in fn:
                    detail = "Try read.py --" + fn["mode"]
                if "attempt" in fn and "certificate" not in fn:
                    attempt = fn["attempt"]
                    detail = attempt.get("unchecked", attempt.get("outside", ""))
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
    for name in counts:
        logs = [u["parse_diagnostics"] for u in units if u["group"] == name and "parse_diagnostics" in u]
        if logs:
            lines.extend(["", f"{name} used the build's warning flags for the Clang inventory.",
                          f"{sum(bool(log) for log in logs)} of {len(logs)} units produced diagnostics.",
                          "See `parse_diagnostics` in `inventory.json`."])
    syntax = {}
    for u in units:
        for fn in u["definitions"]:
            if "features" in fn:
                totals = syntax.setdefault(u["group"], Counter())
                totals["all bodies"] += 1
                totals.update(fn["features"])
    if syntax:
        lines.extend(["", "Syntactic counts in Clang trees, once per definition, including",
                      "macro expansions and unevaluated operands. Categories can overlap.",
                      "These counts don't require the importer to accept the body.", "",
                      "| Construct | " + " | ".join(syntax) + " |", "| --- |" + " ---: |" * len(syntax)])
        for key in sorted(set().union(*syntax.values())):
            lines.append(f"| {key} | " + " | ".join(str(c[key]) for c in syntax.values()) + " |")
    if any("gcc_info" in u for u in units):
        lines.extend(["", "GCC -aux-info supplies names and source lines only. A graph requires reading the body."])
        for name in counts:
            checks = [u["clang_check"] for u in units if u["group"] == name and "clang_check" in u]
            if checks:
                passed = sum(c.get("accepted") is True for c in checks)
                refused = sum(c.get("accepted") is False for c in checks)
                lines.append(f"- Clang on {name} expansions accepted {passed}, refused {refused}, "
                             f"and left {len(checks) - passed - refused} undetermined.")
    attempts = [f for u in units for f in u["definitions"] if "attempt" in f]
    if attempts:
        certified = sum("certificate" in f for f in attempts)
        unchecked = sum("unchecked" in f["attempt"] for f in attempts)
        lines.extend(["", f"Of {len(attempts)} candidate definitions, {certified} passed, "
                      f"{len(attempts) - certified - unchecked} fell outside the rules and {unchecked} failed checking.",
                      "Each proof reads selected definitions. Pointer pairs also check a typedef,",
                      "the struct prefix through its first member and the reported layout.",
                      "Other field rules check a record typedef and use the compiler's type and layout measurements.",
                      "The build, preprocessing and choice of input interval remain external."])
        if any("previous_inventory" in f["attempt"] for f in attempts):
            lines.extend(["", "This report adds one conversion proof. Other results come from the earlier inventory.",
                          "See `previous_inventory` and `previous_sha256` in the corresponding attempt."])
    lines.extend([
        "", "Definitions count once per build entry. Unparsed units have unknown coverage.",
        "Same name counts a text symbol in the corresponding object. An absent name",
        "alone cannot distinguish inlining, removal or renaming. Graphs count imports",
        "before proof checking in the unsigned reader. The record reader is separate.",
        "Proved counts successful object certificates from all readers, including",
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
    inventory_options = cli.add_mutually_exclusive_group()
    inventory_options.add_argument("--gcc-info", action="store_true",
                                   help="use GCC or MinGW -aux-info for an inventory without Clang")
    inventory_options.add_argument("--build-warnings", action="store_true",
                                   help="inventory with recorded warning flags and retain Clang diagnostics")
    cli.add_argument("--check-clang", action="store_true",
                     help="with --gcc-info, also check whether Clang can parse each GCC expansion")
    cli.add_argument("--prove-constants", action="store_true",
                     help="check self-contained unsigned f(void) returns against immediate moves in their objects")
    cli.add_argument("--prove-strings", type=Path, metavar="IMAGE",
                     help="check string returns against the objects and observations from a linked image")
    cli.add_argument("--prove-pointers", action="store_true",
                     help="check pairs that get and set an initial void * field in one object")
    cli.add_argument("--prove-fields", action="store_true",
                     help="check direct member returns or address calculations against measured layouts")
    opt = cli.parse_args()
    if opt.check_clang and not opt.gcc_info:
        cli.error("--check-clang requires --gcc-info")
    prove_objects = opt.prove_constants or opt.prove_strings or opt.prove_pointers or opt.prove_fields
    if prove_objects:
        import accessors
        import fields
        from leaves import prove
        from k1 import ROOT
        if Path.cwd() != ROOT:
            cli.error("run the object proofs from the Heather repository root")
        if opt.prove_strings and (len(opt.databases) != 1 or not opt.prove_strings.is_file()):
            cli.error("--prove-strings needs a linked image and one database")
    opt.out.mkdir(parents=True)
    units = []
    for i, db in enumerate(opt.databases):
        def on_unit(unit, tree, expanded):
            if opt.prove_constants or opt.prove_strings:
                prove(opt.out / "proofs" / str(i + 1), unit, expanded,
                      constants=opt.prove_constants, image=opt.prove_strings)
            if opt.prove_pointers:
                accessors.prove(opt.out / "proofs" / str(i + 1), unit, expanded)
            if opt.prove_fields:
                fields.prove(opt.out / "proofs" / str(i + 1), unit, expanded)

        units.extend(inventory(db, f"{i + 1} {db.resolve().parent.name}", on_unit if prove_objects else None,
                               gcc_info=opt.gcc_info, check_clang=opt.check_clang,
                               build_warnings=opt.build_warnings))
    report(opt.out, units)
    if any("unchecked" in f.get("attempt", {}) for u in units for f in u["definitions"]):
        cli.exit(1, "A candidate failed checking. See the per-function diagnostics.\n")


if __name__ == "__main__":
    main()
