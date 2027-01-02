#!/usr/bin/env python3
"""Check new field questions against an existing record_edits.py --infer run."""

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
from record_questions import Context, buffer, header


def imports(folder, source_only):
    """Read the checked inputs, without trusting the proposed field values."""
    receipt = folder / "report.json"
    report = json.loads(receipt.read_bytes())
    entry = report["entry"]
    require(entry in ("contracts.hthr", "inferred.hthr", "client.hthr") and report.get("contracts"),
            "use a record_edits.py run with --infer")
    verify_replay(folder, entry[:-5], dict(report["full"], sha256=report["generated"][entry],
                                          wire_sha256=report["wire_sha256"]))
    replay = report["replay"]
    require(digest(folder / entry[:-5] / "proof.k1") == replay["sha256"], "changed proof selection")
    for mode in ("arena", "ref"):
        r = replay[mode]
        require(r["mode"] == mode and r["entries"] == replay["arena"]["entries"] > 0
                and not (r["axioms"] or r["unfinished"] or r["dependent"]), f"incomplete {mode} replay")
    modules = ["comparison.hthr", "contracts.hthr"]
    objects = [] if source_only else report["objects"]
    if objects:
        modules.extend(["objects.hthr", "inferred.hthr"])
    hashes = {name: report["generated"][name] for name in modules}
    require(all(digest(folder / name) == value for name, value in hashes.items()), "changed import")
    contexts, symbols = [], {}
    require(report["contracts"].keys() == report["models"].keys(), "wrong set of data models")
    by_model = {k: [] for k in report["contracts"]}
    roots = set(replay["roots"])
    for i, obj in enumerate(objects):
        label, model = obj["label"], obj["model"]
        require(label == f"Object{i}" and model in by_model, "unexpected object")
        call = report["contracts"][model]["calls"][label]
        require(call["both"] and call["theorems"] and set(call["theorems"]) <= roots,
                f"{label} lacks a two-kernel call proof, use --source-only for source questions")
        require(digest(Path(obj["path"])) == obj["symbol"]["object_sha256"], f"changed {label} object")
        by_model[model].append(label)
        symbols[label] = dict(path=obj["path"], sha256=obj["symbol"]["object_sha256"])
    for key, contract in report["contracts"].items():
        require(contract["roots"] and set(contract["roots"]) <= roots, "missing source proof")
        require(source_only or set(contract["calls"]) == set(by_model[key]), "incomplete set of compiled calls")
        contexts.append(Context.load(key, contract, by_model[key]))
    inputs = report["inputs"]
    require(set(inputs) in ({"before"}, {"before", "after"}), "unexpected input files")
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
    if "the function can write this field" in error:
        return "the contract writes this field"
    if "there is no instance of" in error:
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
    top = header(bool(info["objects"]))
    template = out / "answers.hthr"
    template.write_text(top)
    rows, accepted, names = [], [], []
    with Session(template) as session:
        timings = session.open()
        print(f"Loaded {timings['imports']} entries in {timings['startup_us']/1e6:.3f} s. "
              f"Checking {len(contexts)} layouts and {len(info['objects'])} objects.", flush=True)
        for i, line in enumerate(questions(lines), 1):
            start = perf_counter_ns()
            try:
                body, roots = buffer(line, i, contexts, "after" in info["inputs"])
            except RuntimeError as exc:
                rows.append(dict(query=line, status="invalid", reason=str(exc)))
                print(f"Invalid    {line}  ({exc})", flush=True)
                continue
            path = out / f"question{i}.hthr"
            path.write_text(top + body)
            row = session.submit(path)
            row.update(query=line, file=path.name, sha256=digest(path),
                       wall_us=(perf_counter_ns() - start) // 1000)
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
        if "file" in row:
            require(digest(out / row["file"]) == row["sha256"], "changed question")
    save(out / "report.json", result)
    return all(row["status"] == "checked" for row in rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="a record import with --infer or --keep")
    cli.add_argument("--out", required=True, type=Path, help="a fresh folder for the answers")
    cli.add_argument("--source-only", action="store_true", help="skip all compiled calls")
    cli.add_argument("--ask", action="append", help="a question such as 'p->x == old + 1' or 'keep p->y' "
                     "(repeatable, default reads one line at a time until EOF)")
    args = cli.parse_args()
    try:
        if not run(args.folder, args.out, args.ask, args.source_only):
            cli.exit(1, f"One or more questions were not proved. See {args.out / 'report.json'}\n")
    except (OSError, RuntimeError, KeyError, ValueError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(2, f"{exc}\n")


if __name__ == "__main__":
    main()
