#!/usr/bin/env python3
"""Prove the effect of reordering field assignments in two complete C files."""

import argparse
from copy import deepcopy
import os
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, check, require
from lift_libuv import save
from rapid import slice_proof
from read import TARGETS, invoke, sha256
from record_layout import proposal
from record_proof import MODELS, client, observed, symbol
from record_text import read


def wrong_layouts(rec):
    for key in ("size", "align"):
        yield key, {**rec, key: rec[key] + 1}
    for i in range(len(rec["fields"])):
        copy = deepcopy(rec)
        copy["fields"][i]["at"] += 1
        yield f"field{i}", copy


def controls(out, models):
    """Change only the claimed result. Keep the measured file and header fixed."""
    bad = ["import self::comparison;", "import examples::c::record::observe;", "import std::core::option;",
           "namespace C::Source::Records::Comparison::Mutations {"]
    goals = []
    for model, info in models.items():
        key = model.upper()
        for i, (tag, rec) in enumerate(info["records"].items()):
            for field, wrong in wrong_layouts(rec):
                test = f"wrong_{model}_{i}_{field}"
                goals.append(test)
                bad.append(f"""    theorem {test}:
        decls.observe({key}::model, {symbol(tag)}) = Some({observed(tag, wrong)})
    {{
        rw(Header::observe, {key}::closed);
        Refl()
    }}""")
    bad.append("}")
    errors = refuses(out / "wrong.hthr", "\n".join(bad) + "\n", goals)
    require(all("proves an equality only when both sides compute to the same value" in error for error in errors), errors)
    print("  rejected", len(goals), "incorrect layout claims", flush=True)
    return goals


def inspect(before, after, selected):
    require(before.header == after.header, "expected the same declarations, parameters and function name")
    results = {}
    for model in selected:
        for target in MODELS[model]:
            for file in (before, after):
                info = proposal(file, target)
                require(results.setdefault(model, info) == info,
                        f"Clang's declarations or layouts disagree for {model} at {target}")
    return results


def run(args):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    files = dict(before=args.before, after=args.after)
    data = {name: p.read_bytes() for name, p in files.items()}
    before, after = read(data["before"]), read(data["after"])
    models = inspect(before, after, MODELS if args.model == "both" else [args.model])
    proof, roots = client(before, after, models)
    out.mkdir()
    source = out / "comparison.hthr"
    wire = source.with_suffix(".k1")
    source.write_text(proof)
    full = check(source, wire=wire, seconds=600, arena_fuel=3_000_000_000)
    replay = slice_proof(source, wire, roots, allow_partial=False)
    rejected = controls(out, models) if args.controls else []
    require(data == {name: p.read_bytes() for name, p in files.items()} and source.read_text() == proof,
            "changed input or generated proof")
    clang = os.environ.get("CLANG", "clang")
    report = dict(inputs={k: sha256(v) for k, v in data.items()}, models=models,
                  clang=invoke([clang, "--version"]).decode().splitlines()[0],
                  targets={m: [TARGETS[t] for t in MODELS[m]] for m in models},
                  source_sha256=sha256(proof.encode()), wire_sha256=sha256(wire.read_bytes()),
                  full=full, replay=replay, rejected=rejected)
    save(out / "report.json", report)
    print(f"Checked {before.header.name} on {', '.join(models)} in both kernels. See {out / 'report.json'}.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("before", type=Path)
    cli.add_argument("after", type=Path)
    cli.add_argument("--out", required=True, type=Path, help="a fresh directory in the checkout")
    cli.add_argument("--model", choices=["both", *MODELS], default="both")
    cli.add_argument("--controls", action="store_true", help="also try changing each layout result")
    try:
        run(cli.parse_args())
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
