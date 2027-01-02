#!/usr/bin/env python3
"""Check two consecutive record functions and the obligations of a compiled caller."""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import struct

from k1 import ROOT, check, require
from lift_libuv import save
from rapid import slice_proof
from read import TARGETS, invoke, sha256
import record_build
import record_chain_proof as chain
import record_driver
from record_edits import inspect
import record_infer
import record_object
from record_proof import MODELS, PREFIX, client
from record_text import File, read


@dataclass
class Unit:
    path: Path
    file: File
    models: dict
    contracts: dict

    @classmethod
    def load(cls, path, selected):
        file = read(path.read_bytes())
        models = inspect(file, None, selected)
        contracts = {k: record_infer.propose(file, k, info) for k, info in models.items()}
        return cls(path, file, models, contracts)

    def generate(self, args, side, start, generated, queries=()):
        namespace = PREFIX + side.title() + "::"
        out = args.out / side
        out.mkdir()
        text, roots = client(self.file, None, self.models, selectors=True, queries_for=queries, namespace=namespace)
        code = {"comparison.hthr": text}
        supplied = getattr(args, side + "_object")
        job = argparse.Namespace(out=out, object=supplied, compile=args.compile, opt=args.opt,
                                 require_both=bool(supplied or args.compile))
        samples, objects = record_build.prepare(job, {"before": self.file.data}, self.file.header, self.models,
                                                namespace=namespace, start=start)
        if samples:
            code["objects.hthr"], extra = record_object.proof(samples)
            roots.extend(extra)
        inferred, goals, contracts = record_infer.proof(self.contracts, False, samples, namespace=namespace)
        code.update(inferred)
        roots.extend(goals)
        for name, source in code.items():
            path = out / name
            path.write_text(source)
            generated[path] = source
        return samples, roots, dict(function=self.file.header.name, sha256=sha256(self.file.data), models=self.models,
                                    contracts=contracts, objects=objects)


def plan(first, second):
    require(first.file.header.items == second.file.header.items, "use the same declarations in both files")
    plans = {}
    for key, one in first.contracts.items():
        two = second.contracts[key]
        a = dict(first.models[key]["params"])[one.root]
        b = dict(second.models[key]["params"])[two.root]
        require(a == b, "the two destinations have different record types")
        plans[key] = chain.Plan(key, one, two, first.models[key])
    return plans


def run(args):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    keys = MODELS if args.model == "both" else [args.model]
    require(not (args.caller_object or args.library or args.controls) or args.caller,
            "--caller-object, --library and --controls need --caller")
    first, second = (Unit.load(p, keys) for p in (args.first, args.second))
    plans = plan(first, second)
    driver = record_driver.checked_input(args, first, second, plans) if args.caller else None
    queries = tuple(dict.fromkeys(route for p in plans.values() for _, route in p.kept))
    out.mkdir()
    generated = {}
    left, source, one = first.generate(args, "first", 0, generated)
    right, target, two = second.generate(args, "second", len(left), generated, queries)
    # Keep the C caller independent of machine imports. A subsequent
    # source question reuses exactly this proof, even on a large build.
    split = bool(driver and (args.compile or args.caller_object))
    text, goals, effects = chain.proof(plans, left, right, imported=split)
    roots = list(dict.fromkeys(source + target + goals))
    main = out / "chain.hthr"
    generated[main] = chain.proof(plans, [], [])[0] if split else text
    main.write_text(generated[main])
    if split:
        pairs = out / "pairs.hthr"
        pairs.write_text(text)
        generated[pairs] = text
    details = {}
    if driver:
        main, extra, details["driver"], items = record_driver.build(args, driver, plans, one, two, generated)
        roots.extend(extra)
    wire = main.with_suffix(".k1")
    full = check(main, wire=wire, seconds=1200, arena_fuel=3_000_000_000)
    replay = slice_proof(main, wire, roots, allow_partial=False, ref_fuel=250_000_000)
    if args.controls:
        record_driver.controls(out, details["driver"], driver, plans, items)
    for unit, samples, report in [(first, left, one), (second, right, two)]:
        require(unit.path.read_bytes() == unit.file.data, f"changed {unit.path}")
        record_build.unchanged(samples, report["objects"])
    if driver:
        record_driver.unchanged(args.caller, details["driver"])
    require(all(p.read_text() == data for p, data in generated.items()), "changed generated proof")
    clang = invoke([os.environ.get("CLANG", "clang"), "--version"]).decode().splitlines()[0]
    save(out / "report.json", dict(first=one, second=two, clang=clang, effects=effects,
        targets={m: [TARGETS[t] for t in MODELS[m]] for m in keys}, full=full, replay=replay,
        generated={str(p.relative_to(out)): sha256(t.encode()) for p, t in generated.items()},
        wire_sha256=sha256(wire.read_bytes()), **details))
    print(f"Checked {one['function']} then {two['function']} on the same record.")
    for model, info in effects.items():
        print(f"  {model}  {info['first']} and {info['second']} denote the same address")
        for item in info["supplied"]:
            print(f"    {item['previous']} supplies {item['input']} ({item['bytes']} bytes)")
        for field in info["saved"]:
            print(f"    {field} retains the first call's value")
        print(f"    {len(info['pairs'])} compiled pairs")
    if driver:
        links = details["driver"]["libraries"]
        print(f"Checked the entire caller {details['driver']['function']} and both argument lists.")
        if links:
            count = len({item["directory"] for item in links})
            if len(links) == 1:
                print("Checked the linked library through the outer return.")
            else:
                print(f"Checked {len(links)} links through the outer return ({count} distinct files).")
    elif left:
        print("The compiled caller must enter the second function and preserve live bytes between calls.")
    print(f"Both kernels checked {len(roots)} named results. See {out / 'report.json'}.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for side in ("first", "second"):
        cli.add_argument(side, type=Path)
        cli.add_argument(f"--{side}-object", type=Path, action="append", default=[],
                         help=f"existing ELF or COFF object for the {side} function (repeatable)")
    cli.add_argument("--caller", type=Path,
                     help="prove the forwarding caller from its file and, with --compile, check each link")
    cli.add_argument("--caller-object", type=Path, action="append", default=[],
                     help="existing ELF or COFF caller object (repeatable)")
    cli.add_argument("--library", type=Path,
                     help="check this existing shared library against one triple of objects without linking")
    cli.add_argument("--controls", action="store_true", help="try changed addresses and bytes with --caller")
    cli.add_argument("--out", required=True, type=Path, help="a fresh directory in this checkout")
    cli.add_argument("--model", choices=["both", *MODELS], default="both")
    record_build.compiler_options(cli)
    try:
        run(cli.parse_args())
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, struct.error, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
