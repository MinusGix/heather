#!/usr/bin/env python3
"""Check scalar functions in a C file or an audit against the x86-64 objects.

By default prove that the selected C expression is defined for all arguments.
For a partial function, request that narrower claim explicitly and give one
defined and one undefined input. The checker verifies the witnesses too.
"""

import argparse
import itertools
import json
from pathlib import Path
import subprocess

from check import targets
from compile_commands import DIALECTS
from k1 import ROOT, require
from scalar_compare import read_condition
from scalar_condition import options
from scalar_link import check_images
from scalar_proof import prove
from scalar_select import collect, direct, existing


def read_builds(opt, record, path, databases, entry, group):
    for database in databases:
        index = len(record["builds"])
        unit, source = existing(path.resolve(), database, entry, index, opt.out, opt.select, record["skipped"])
        record["builds"].append(dict(source, group=group))
        if unit:
            record["units"].append(dict(unit, compiler=str(database), group=group))


def compile_source(opt, record, path, wrap, group):
    for label, _, cc, args in targets(opt.windows):
        flags = [*args, "-std=" + opt.std, "-" + opt.opt, *(["-fwrapv"] if wrap else [])]
        for entry in opt.include:
            flags.extend(["-I", str(entry.resolve())])
        flags.extend("-D" + macro for macro in opt.define)
        units = record["units"]
        builds = record["compilations"]
        unit = direct(path.resolve(), opt.out, len(builds), cc, flags, opt.select, record["skipped"])
        builds.append(dict(compiler=label, source=str(path.resolve()), flags=flags,
                           entry=unit["entry"] if unit else None))
        if unit:
            unit.update(compiler=label, group=group)
            units.append(unit)


def calling_pairs(units, changes):
    """Same symbol and ABI. Leave speed, layout and required CPU features independent."""
    groups = {}
    for unit in units:
        for f in unit["functions"]:
            key = unit["abi"], f["id"], None if changes else unit["source"]
            groups.setdefault(key, []).append((unit.get("group", "original"), f))
    for group in groups.values():
        for (left, a), (right, b) in itertools.permutations(group, 2):
            if not changes or (left, right) == ("original", "revision"):
                yield a, b


def annotate(units, requested, group):
    partial = {}
    for name, *numbers in requested:
        require(name not in partial, f"repeated partial definition for {name} in {group}")
        args = [int(n, 0) for n in numbers]
        require(all(-(2 ** 31) <= n < 2 ** 32 for n in args), "use 32-bit argument words")
        partial[name] = [n % 2 ** 32 for n in args]
    selected = [unit for unit in units if unit.get("group", "original") == group]
    for unit in selected:
        names = {f["id"] for f in unit["functions"]}
        print(unit["entry"], unit["abi"], unit["mode"], ", ".join(sorted(names)), flush=True)
        for f in unit["functions"]:
            if f["id"] in partial:
                f["witnesses"] = partial[f["id"]]
    for name in partial:
        require(any(f["id"] == name and "witnesses" in f for u in selected for f in u["functions"]),
                f"no matching partial definition for {name} in {group}")


def run(opt):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    condition = read_condition(opt) if opt.when else None
    opt.out = opt.out.resolve()
    opt.out.mkdir(parents=True)
    if opt.inventory:
        record = collect(opt.inventory, opt.out, opt.select)
    elif opt.database:
        record = dict(units=[], builds=[], skipped=[])
        read_builds(opt, record, opt.source, opt.database, opt.entry, "original")
        if opt.replace:
            read_builds(opt, record, opt.replace, opt.replacement_database, opt.replacement_entry, "revision")
    else:
        record = dict(units=[], skipped=[], compilations=[])
        compile_source(opt, record, opt.source, opt.wrap, "original")
        if opt.replace:
            compile_source(opt, record, opt.replace, opt.replacement_wrap, "revision")
    units = record["units"]
    annotate(units, opt.partial, "original")
    annotate(units, opt.replacement_partial, "revision")
    changes = bool(opt.replace)
    pairs = list(calling_pairs(units, changes))
    if condition:
        record["condition"] = condition.receipt()
    path = opt.out / "receipt.json"

    def save():
        path.write_text(json.dumps(record, indent=2) + "\n")

    save()
    print(len(record["skipped"]), "unselected symbols, see", path)
    if opt.list:
        return
    required = record.get("builds", []) if opt.database else record.get("compilations", [])
    require(units and all(b["entry"] for b in required),
            "a compilation has no scalar definition to prove, see the skipped symbols in the receipt")
    if changes:
        require(pairs and all(any(a is f for a, _ in pairs) for u in units if u["group"] == "original"
                              for f in u["functions"]), "missing replacement with the same ABI and symbol")
    proof = prove(opt.out, units, pairs, condition=condition)
    record["proof"] = proof
    record["replacements"] = [
        dict(before=a["theorem"], after=b["theorem"], theorem=f"C::Object::Scalar::Change{i}::supplies")
        for i, (a, b) in enumerate(pairs)]
    save()
    rows = [f for u in units for f in u["functions"]]
    n = sum("witnesses" in f for f in rows)
    print(len(rows) - n, "total and", n, "partial scalar checks,", len(pairs), "replacement directions")
    if condition:
        label = "exact domain of agreement" if condition.exact else "sufficient condition"
        print("Conditional replacements only.", condition.facts["function"], "is a checked", label)
    if opt.image:
        images = [(u["entry"], path) for u, path in zip(units, opt.image, strict=True)]
        check_images(opt.out, images, opt.caller or "main", opt.out / "linked")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, nargs="?", help="trusted C file")
    cli.add_argument("--inventory", type=Path, action="append", help="trusted audit inventory, repeat for comparisons")
    cli.add_argument("--database", type=Path, action="append",
                     help="select the source and existing object from compile_commands.json, repeat to compare")
    cli.add_argument("--entry", type=int, help="zero-based index to disambiguate one --database")
    cli.add_argument("--replacement-database", type=Path, action="append",
                     help="use existing objects for --replace with --database, repeat to compare")
    cli.add_argument("--replacement-entry", type=int, help="index in a single --replacement-database")
    cli.add_argument("--image", type=Path, action="append",
                     help="also check the linked calls, one executable per database, originals then revisions")
    cli.add_argument("--caller", help="symbol making the direct calls in --image, default main")
    cli.add_argument("--select", help="select a single global definition by name")
    cli.add_argument("--out", required=True, type=Path, help="new directory for inputs, proof and receipt")
    cli.add_argument("--list", action="store_true", help="inspect candidates without proving them")
    cli.add_argument("--std", choices=DIALECTS, help="C standard for compiling a file, default c17")
    cli.add_argument("--opt", choices=("O1", "O2", "O3", "Os"), help="optimization level, default O2")
    cli.add_argument("--windows", action="store_true", help="also build with MinGW GCC and Clang's MSVC target")
    cli.add_argument("-I", dest="include", type=Path, action="append", default=[])
    cli.add_argument("-D", dest="define", action="append", default=[])
    cli.add_argument("--wrap", action="store_true", help="compile the first file with -fwrapv and use wrap semantics")
    cli.add_argument("--replace", type=Path, help="compile a revision and check that it supplies the original contract")
    cli.add_argument("--replacement-wrap", action="store_true", help="compile the revision with -fwrapv")
    options(cli)
    cli.add_argument("--partial", nargs=5, action="append", default=[], metavar=("NAME", "X", "Y", "I", "J"),
                     help="the original is defined at (X,Y) and undefined at (I,J), use zero for unused arguments")
    cli.add_argument("--replacement-partial", nargs=5, action="append", default=[],
                     metavar=("NAME", "X", "Y", "I", "J"),
                     help="like --partial for the revision. The replacement contract still applies")
    opt = cli.parse_args()
    if bool(opt.inventory) == bool(opt.source):
        cli.error("choose one source file or one or more --inventory paths")
    if opt.inventory and any([opt.windows, opt.std, opt.opt, opt.wrap, opt.replace, opt.include, opt.define]):
        cli.error("inventories use their original build settings")
    if opt.database and (not opt.source or any([opt.windows, opt.std, opt.opt, opt.wrap, opt.replacement_wrap,
                                               opt.include, opt.define])):
        cli.error("--database requires a source and uses its original build settings")
    if bool(opt.database and opt.replace) != bool(opt.replacement_database):
        cli.error("with compilation databases supply --database, --replace and --replacement-database together")
    if opt.entry is not None and len(opt.database or []) != 1:
        cli.error("--entry requires exactly one --database")
    if opt.replacement_entry is not None and len(opt.replacement_database or []) != 1:
        cli.error("--replacement-entry requires exactly one --replacement-database")
    if opt.image and (opt.list or len(opt.image) != len(opt.database or []) + len(opt.replacement_database or [])):
        cli.error("use one --image per compilation database without --list")
    if opt.caller is not None and (not opt.image or not opt.caller):
        cli.error("--caller requires a name and --image")
    if opt.replacement_wrap and not opt.replace:
        cli.error("--replacement-wrap requires --replace")
    if opt.replacement_partial and not opt.replace:
        cli.error("--replacement-partial requires --replace")
    if opt.when and (not opt.replace or not opt.select):
        cli.error("--when requires --replace and --select NAME")
    if (opt.exact or opt.defined_at) and not opt.when:
        cli.error("--exact and --defined-at require --when DIR")
    opt.std = opt.std or "c17"
    opt.opt = opt.opt or "O2"
    try:
        run(opt)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
