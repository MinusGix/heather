#!/usr/bin/env python3
"""Check fields and proposed callee edits on an imported C function or a forwarding caller."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

from k1 import ROOT, check, require, verify_replay
from lift_libuv import digest, save
from proof_session import Session
from rapid import slice_proof
import record_chain_questions
from record_proof import PREFIX
import record_questions
import record_replacements
from record_questions import Context


def function_imports(report, roots, source_only):
    modules = ["comparison.hthr", "contracts.hthr"]
    objects = [] if source_only else report["objects"]
    if objects:
        modules.extend(["objects.hthr", "inferred.hthr"])
    contexts, symbols = [], {}
    require(report["contracts"].keys() == report["models"].keys(), "wrong set of data models")
    by_model = {k: [] for k in report["contracts"]}
    for i, obj in enumerate(objects):
        label, model = obj["label"], obj["model"]
        require(label == f"Object{i}" and model in by_model, "unexpected object")
        call = report["contracts"][model]["calls"][label]
        require(call["both"] and call["theorems"] and set(call["theorems"]) <= roots,
                f"{label} lacks a two-kernel call proof, use --source-only for source questions")
        by_model[model].append(label)
        symbols[label] = dict(path=obj["path"], sha256=obj["symbol"]["object_sha256"])
    for key, contract in report["contracts"].items():
        require(contract["roots"] and set(contract["roots"]) <= roots, "missing source proof")
        require(source_only or set(contract["calls"]) == set(by_model[key]), "incomplete set of compiled calls")
        contexts.append(Context.load(key, contract, by_model[key]))
    inputs = report["inputs"]
    require(set(inputs) in ({"before"}, {"before", "after"}), "unexpected input files")
    return inputs, modules, symbols, contexts


def caller_imports(report, roots, source_only):
    """Use a fixed list of module paths. Validate every linked triple."""
    driver = report["driver"]
    first, second = report["first"], report["second"]
    require(first["contracts"].keys() == second["contracts"].keys() == report["effects"].keys(),
            "wrong set of data models")
    modules = ["chain.hthr", "caller.hthr"]
    separate = "pairs.hthr" in report["generated"]
    images = {k: [] for k in report["effects"]}
    inputs = dict(first=first["sha256"], second=second["sha256"], caller=driver["sha256"])
    symbols, labels = {}, {}
    for side in ("first", "second"):
        unit = report[side]
        modules.extend([f"{side}/comparison.hthr", f"{side}/contracts.hthr"])
        if unit["objects"] and (not source_only or not separate):
            # Older proofs put the machines in the same module as the C chain.
            modules.extend([f"{side}/objects.hthr", f"{side}/inferred.hthr"])
        if source_only:
            continue
        for obj in unit["objects"]:
            label, k = obj["label"], obj["model"]
            require(label == f"Object{len(labels)}" and k in images, "unexpected callee object")
            call = unit["contracts"][k]["calls"][label]
            require(call["both"] and call["theorems"] and set(call["theorems"]) <= roots, "missing callee proof")
            labels[label] = side, k
            symbols[label] = dict(path=obj["path"], sha256=obj["symbol"]["object_sha256"])
    if not source_only and driver["libraries"]:
        if separate:
            modules.append("pairs.hthr")
        modules.extend(["driver.hthr", "images.hthr", "relocated.hthr"])
        callers = {c["build"]: c for c in driver["callers"]}
        require(len(callers) == len(driver["callers"]), "duplicate caller object")
        for i, c in enumerate(callers.values()):
            symbols[f"Caller{i}"] = dict(path=c["path"], sha256=c["sha256"])
        seen = set()
        for i, lib in enumerate(driver["libraries"]):
            k = lib["model"]
            prefix = f"{PREFIX}Chain::{k.upper()}::Image{i}::"
            require(k in images and lib["caller"] in callers and labels[lib["first"]] == ("first", k)
                    and labels[lib["second"]] == ("second", k), "wrong object triple")
            require(lib["built"] == prefix + "built" and
                    {lib[key] for key in ("built", "original", "installed", "directory", "theorem")} <= roots,
                    "missing proof for the linked program")
            seen.add(lib["caller"])
            images[k].append(i)
            symbols[f"Image{i}"] = dict(path=lib["image"], sha256=lib["sha256"])
        require(seen == callers.keys(), "missing linked caller")
    elif not source_only:
        require(not labels and not driver["callers"], "use a linked caller or --source-only")
    contexts = []
    for k, rows in images.items():
        require(f"{PREFIX}Chain::{k.upper()}::run" in roots, "missing proof of the source caller")
        ctx = Context.load(k, first["contracts"][k], ())
        contexts.append(record_chain_questions.Caller(ctx, second["contracts"][k]["root"], tuple(rows)))
    return inputs, modules, symbols, contexts


def imports(folder, source_only):
    """Read the checked inputs, without trusting the proposed field values."""
    receipt = folder / "report.json"
    report = json.loads(receipt.read_bytes())
    if "driver" in report:
        entry = "driver.hthr" if report["driver"]["libraries"] else "caller.hthr"
        plan = caller_imports
    else:
        entry = report.get("entry")
        require(entry in ("contracts.hthr", "inferred.hthr", "client.hthr") and report.get("contracts"),
                "use a record_edits.py run with --infer or a record_chain.py run with --caller")
        plan = function_imports
    verify_replay(folder, entry[:-5], dict(report["full"], sha256=report["generated"][entry],
                                          wire_sha256=report["wire_sha256"]))
    replay = report["replay"]
    require(digest(folder / entry[:-5] / "proof.k1") == replay["sha256"], "changed proof selection")
    for mode in ("arena", "ref"):
        r = replay[mode]
        require(r["mode"] == mode and r["entries"] == replay["arena"]["entries"] > 0
                and not (r["axioms"] or r["unfinished"] or r["dependent"]), f"incomplete {mode} replay")
    inputs, modules, symbols, contexts = plan(report, set(replay["roots"]), source_only)
    hashes = {name: report["generated"][name] for name in modules}
    require(all(digest(folder / name) == value for name, value in hashes.items()), "changed import")
    for label, item in symbols.items():
        require(digest(Path(item["path"])) == item["sha256"], f"changed {label} object")
    info = dict(receipt_sha256=digest(receipt), modules=hashes, inputs=inputs, objects=symbols)
    return info, contexts


def unchanged(folder, out, info):
    require(digest(folder / "report.json") == info["receipt_sha256"], "changed receipt")
    for name, want in info["modules"].items():
        require(digest(out / name) == digest(folder / name) == want, f"changed module {name}")
    for label, item in info["objects"].items():
        require(digest(Path(item["path"])) == item["sha256"], f"changed {label} object")


def questions(lines):
    if lines:
        yield from lines
    else:
        while True:
            try:
                line = input("ask> " if sys.stdin.isatty() else "")
            except EOFError:
                return
            if line.strip():
                yield line.strip()


def explanation(error):
    """Distinguish ordinary failed proofs from an unexpected checker error."""
    if "different declarations, signature or body" in error:
        return "the replacement does not match the checked declarations and signature"
    if "cannot resolve the types or field path of assignment" in error:
        return "the replacement has an unresolved field or incompatible value"
    if "cannot move a write across a possibly overlapping field" in error:
        return "the writes may overlap"
    if "the function can write this field" in error:
        return "the contract writes this field"
    if "there is no instance of" in error:
        if "Permutation::Solution" in error:
            return "no proof that the edit preserves the writes"
        if "Query::Pick" in error:
            return "the checked postcondition does not give that value"
        if "Named::Meaning" in error:
            return "no matching input, constant or old counter"
        if "Path::At" in error or "Path::Check" in error:
            return "no proof that this field is separate from the writes"
        if "Query::Located" in error:
            return "cannot locate this field"
    raise RuntimeError(f"unexpected proof error: {error[:600]}")


def edit(out, lines, contexts, info):
    caller = "caller" in info["inputs"]
    proof = record_chain_questions if caller else record_questions
    compiled = bool(info["objects"])
    top = proof.header(compiled)
    if caller:
        top += record_replacements.header(compiled)
    count = sum(len(ctx.images) for ctx in contexts) if caller else len(info["objects"])
    unit = "linked builds" if caller else "objects"
    template = out / "answers.hthr"
    template.write_text(top)
    rows, accepted, names = [], [], []
    with Session(template) as session:
        timings = session.open()
        print(f"Loaded {timings['imports']} entries in {timings['startup_us']/1e6:.3f} s. "
              f"Checking {len(contexts)} layouts and {count} {unit}.", flush=True)
        for i, line in enumerate(questions(lines), 1):
            start = perf_counter_ns()
            edits = {}
            try:
                if line.split(maxsplit=1)[:1] == ["replace"]:
                    require(caller, "replacement questions need a run with --caller")
                    body, roots, edits = record_replacements.buffer(line, i, contexts, out)
                else:
                    body, roots = proof.buffer(line, i, contexts, "after" in info["inputs"])
            except RuntimeError as exc:
                rows.append(dict(query=line, status="invalid", reason=str(exc)))
                print(f"Invalid    {line}  ({exc})", flush=True)
                continue
            path = out / f"question{i}.hthr"
            path.write_text(top + body)
            row = session.submit(path)
            row.update(query=line, file=path.name, sha256=digest(path),
                       wall_us=(perf_counter_ns() - start) // 1000)
            if edits:
                row["replacements"] = edits
            if row["status"] == "checked":
                row["roots"] = roots
                accepted.append(body)
                names.extend(roots)
                print(f"Checked    {line}  ({len(roots)} claims in {row['wall_us']/1000:.1f} ms)", flush=True)
            else:
                row["reason"] = explanation(row.pop("error"))
                print(f"Unproved   {line}  ({row['reason']}, {row['wall_us']/1000:.1f} ms)", flush=True)
            rows.append(row)
        require(rows, "no questions")
        export = None
        if names:
            timings["combined"], export = session.save(top + "\n".join(accepted))
    return template, rows, names, timings, export


def run(folder, out, lines, source_only):
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    info, contexts = imports(folder, source_only)
    out.mkdir()
    for name in info["modules"]:
        (out / name).parent.mkdir(exist_ok=True)
        (out / name).write_bytes((folder / name).read_bytes())
    unchanged(folder, out, info)
    path, rows, names, timing, export = edit(out, lines, contexts, info)
    result = dict(inputs=info, timing=timing, questions=rows)
    if names:
        wire = path.with_suffix(".k1")
        standalone = check(path, wire=wire, seconds=900, arena_fuel=3_000_000_000)
        require(wire.read_bytes() == export.read_bytes(), "editor and standalone proofs differ")
        result.update(source_sha256=digest(path), wire_sha256=digest(wire), full=standalone,
                      replay=slice_proof(path, wire, names, allow_partial=False, ref_fuel=250_000_000))
        print(f"Identical exports. Both kernels checked {len(names)} claims.", flush=True)
    unchanged(folder, out, info)
    for row in rows:
        for snapshot in row.get("replacements", {}).values():
            require(digest(out / snapshot["file"]) == snapshot["sha256"], "changed replacement snapshot")
        if "file" in row:
            require(digest(out / row["file"]) == row["sha256"], "changed question")
    save(out / "report.json", result)
    return all(row["status"] == "checked" for row in rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="a record import with --infer, --keep or --caller")
    cli.add_argument("--out", required=True, type=Path, help="a fresh folder for the answers")
    cli.add_argument("--source-only", action="store_true", help="skip all compiled calls")
    cli.add_argument("--ask", action="append", help="a question such as 'p->x == old + 1', 'keep p->y' or 'replace first edit.c' "
                     "(repeatable, default reads one line at a time until EOF)")
    args = cli.parse_args()
    try:
        if not run(args.folder, args.out, args.ask, args.source_only):
            cli.exit(1, f"One or more questions were not proved. See {args.out / 'report.json'}\n")
    except (OSError, RuntimeError, KeyError, ValueError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(2, f"{exc}\n")


if __name__ == "__main__":
    main()
