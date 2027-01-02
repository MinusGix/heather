#!/usr/bin/env python3
"""Prove the return of a compiled unsigned minimum or maximum from the C definition."""

import argparse
from pathlib import Path
import struct
import subprocess

from compile_commands import DIALECTS
from contracts import ORDERS
from k1 import ROOT, check, require
from lift_libuv import digest, save
from rapid import slice_proof
from read import sha256
from record_build import BUILDS, selected
from select_input import prepare
from select_proof import module


def saved_object(item):
    key, sep, path = item.partition("=")
    if not sep or not path or key not in BUILDS:
        raise argparse.ArgumentTypeError(f"expected PROFILE=PATH with PROFILE in {', '.join(BUILDS)}")
    return key, Path(path)


def receipt(p, folder):
    for filename, data in [("source.c", p.source), ("expanded.i", p.expanded), ("input.o", p.binary)]:
        require((folder / filename).read_bytes() == data, f"changed {folder / filename}")
    return dict(directory=folder.name, profile=p.key, width=p.bits, contract=p.contract,
                source=p.info, object=p.row, expanded_sha256=sha256(p.expanded))


def run(args):
    keys = selected(args.compile, ["lp64", "llp64"])
    inputs = [(k, None) for k in keys] + args.object
    require(inputs, "select --compile or --object")
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    out.mkdir()
    pairs, folders = [], []
    for i, (key, path) in enumerate(inputs):
        folder = out / (key if path is None else f"saved-{i}-{key}")
        p = prepare(i, key, args.input, args.function, args.prove_as, folder, args.opt, args.std, path,
                    includes=args.include, sysroot=args.sysroot, no_inline=args.no_inline)
        print(f"{folder.name}  {p.contract}  u{p.bits}  {p.row['length']} bytes", flush=True)
        pairs.append(p)
        folders.append(folder)
    text, roots = module(pairs)
    src, wire = out / "selection.hthr", out / "selection.k1"
    src.write_text(text)
    full = check(src, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
    proof = slice_proof(src, wire, roots, allow_partial=False, ref_fuel=40_000_000)
    rejected = []
    if args.controls:
        from select_checks import controls
        rejected = controls(out, pairs)
    require(text == src.read_text(), "certificate changed during checking")
    source = args.input.read_bytes()
    require(all(p.source == source for p in pairs), "input file changed between builds")
    report = dict(function=args.function, source_sha256=sha256(source), dialect=args.std, opt=args.opt,
                  builds=[receipt(p, folder) for p, folder in zip(pairs, folders)],
                  certificate_sha256=digest(src), wire_sha256=digest(wire), **full, proof=proof, rejected=rejected)
    save(out / "report.json", report)
    print(f"{len(roots)} results, {proof['ref']['entries']} entries in both kernels, "
          f"{len(rejected)} rejected controls")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument("function")
    cli.add_argument("--prove-as", choices=sorted(ORDERS), help="otherwise infer from each proposed CMOV")
    cli.add_argument("--compile", action="append", default=[], choices=["all", *BUILDS],
                     help="preprocess and compile with this toolchain (repeatable)")
    cli.add_argument("--object", type=saved_object, action="append", default=[], metavar="PROFILE=PATH",
                     help="use this preprocessor and an existing object, without compiling (repeatable)")
    cli.add_argument("--std", default="c17", choices=DIALECTS)
    cli.add_argument("-I", "--include", type=Path, action="append", default=[], help="header directory (repeatable)")
    cli.add_argument("--sysroot", type=Path, help="system headers for this target")
    cli.add_argument("--no-inline", action="store_true", help="pass -fno-inline to keep called helpers separate")
    cli.add_argument("--opt", default="O2", choices=["O1", "O2", "O3", "Os"])
    cli.add_argument("--out", type=Path, required=True, help="a new directory in this checkout")
    cli.add_argument("--controls", action="store_true", help="also test false claims about every object")
    try:
        run(cli.parse_args())
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, struct.error, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
