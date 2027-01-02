#!/usr/bin/env python3
"""Prove the effect of field updates or a change of assignment order in C files."""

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
import record_build
import record_client
import record_infer
from record_layout import proposal
import record_object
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
    require(after is None or before.header == after.header, "expected the same declarations, parameters and function name")
    results = {}
    for model in selected:
        for target in MODELS[model]:
            for file in ((before, after) if after is not None else (before,)):
                info = proposal(file, target)
                require(results.setdefault(model, info) == info,
                        f"Clang's declarations or layouts disagree for {model} at {target}")
    return results


def run(args, *, application=None, claims=None, infer=False, keep=()):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    files = dict(before=args.before)
    if args.after is not None:
        files["after"] = args.after
    data = {name: p.read_bytes() for name, p in files.items()}
    before = read(data["before"])
    after = read(data["after"]) if "after" in data else None
    models = inspect(before, after, MODELS if args.model == "both" else [args.model])
    queries = record_infer.keep_paths(keep)
    infer = infer or bool(queries)
    proposals = {k: record_infer.propose(before, k, m, keep=queries) for k, m in models.items()} if infer else {}
    proof, roots = client(before, after, models, queries_for=queries,
                          selectors=infer or claims is not None or application is not None)
    out.mkdir()
    source = out / "comparison.hthr"
    source.write_text(proof)
    generated = {source: proof}
    samples, objects = record_build.prepare(args, data, before.header, models)
    main = source
    if samples:
        main = out / "objects.hthr"
        code, paths = record_object.proof(samples)
        main.write_text(code)
        generated[main] = code
        roots.extend(paths)
    inferred = None
    if infer:
        modules, extra, summary = record_infer.proof(proposals, after is not None, samples)
        for name, code in modules.items():
            main = out / name
            main.write_text(code)
            generated[main] = code
        inferred = main.stem
        roots.extend(extra)
    if application or claims:
        if application:
            code, extra = application.proof(models, samples)
            modules = {"client.hthr": code}
        else:
            modules, extra = claims.proof(samples, inferred=inferred)
        for name, code in modules.items():
            path = out / name
            path.write_text(code)
            generated[path] = code
        main = out / "client.hthr"
        roots.extend(extra)
    wire = main.with_suffix(".k1")
    full = check(main, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    replay = slice_proof(main, wire, roots, allow_partial=False, ref_fuel=250_000_000)
    rejected = controls(out, models) if args.controls else []
    if infer and args.controls:
        rejected.extend(record_infer.controls(out, proposals, after is not None))
    if samples and args.controls:
        rejected.extend(record_object.controls(out, samples))
    if application and args.controls:
        rejected.extend(application.controls(out, models, samples))
    record_build.unchanged(samples, objects)
    require(data == {name: p.read_bytes() for name, p in files.items()}
            and all(path.read_text() == text for path, text in generated.items()),
            "changed input or generated proof")
    clang = os.environ.get("CLANG", "clang")
    report = dict(inputs={k: sha256(v) for k, v in data.items()}, models=models,
                  clang=invoke([clang, "--version"]).decode().splitlines()[0],
                  targets={m: [TARGETS[t] for t in MODELS[m]] for m in models},
                  source_sha256=sha256(proof.encode()), wire_sha256=sha256(wire.read_bytes()),
                  entry=main.name, generated={p.name: sha256(t.encode()) for p, t in generated.items()},
                  full=full, replay=replay, rejected=rejected, objects=objects)
    if infer:
        report["contracts"] = summary
    if claims:
        report["client"] = claims.report(out, modules, extra)
    save(out / "report.json", report)
    for key, p in proposals.items():
        print(f"  {key} under the entry conditions in {out / 'contracts.hthr'}")
        for e in p.entries:
            print(f"    {e.show()}")
        for field in summary[key]["preserved"]:
            print(f"    {field} retains its entry value")
    print(f"Checked {before.header.name} on {', '.join(models)}. Full proof in the arena kernel, "
          f"{len(roots)} selected theorems in both kernels. See {out / 'report.json'}.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("before", type=Path)
    cli.add_argument("after", type=Path, nargs="?", help="also prove equivalence to this revision")
    cli.add_argument("--out", required=True, type=Path, help="a fresh directory in the checkout")
    cli.add_argument("--model", choices=["both", *MODELS], default="both")
    cli.add_argument("--infer", action="store_true",
                     help="propose and prove a named field contract and any compiled calls")
    cli.add_argument("--keep", metavar="SELECTOR", action="append", default=[],
                     help="prove that a named field retains its initial value (repeatable, implies --infer)")
    cli.add_argument("--controls", action="store_true", help="also change layouts and any object claims")
    record_build.options(cli)
    record_client.options(cli)
    try:
        args = cli.parse_args()
        run(args, claims=record_client.read(args), infer=args.infer, keep=args.keep)
    except (OSError, RuntimeError, KeyError, ValueError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
