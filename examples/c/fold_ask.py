#!/usr/bin/env python3
"""Try several recurrences against one C import. Check accepted proofs and counterexamples twice."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns

from compile_commands import Unsupported
from fold_questions import Context, Rule
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from proof_session import Session, check_selected, confirm, questions
from read import sha256


def snapshot(folder):
    info = json.loads((folder / "receipt.json").read_bytes())
    c = info.get("contract", {})
    require(info["status"] == "contract checked" and c.get("name") in ("fold", "fnv1a")
            and c.get("rule") == "examples/c/contract/folding.hthr", "start with read.py --fold")
    source = folder / "expanded.i"
    require(info["input_sha256"] == digest(source), "changed preprocessed input")
    name = info["function"]
    require(re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name), "unexpected function name")
    definition = source.read_bytes()[slice(*info["definition"])]
    require(sha256(definition) == info["definition_sha256"], "changed definition")
    checked = info["checked"]
    verify_replay(folder, "loaded", dict(checked, sha256=info["graph_sha256"], wire_sha256=info["wire_sha256"]))
    replay = checked["proof"]
    check_selected(folder, "loaded", replay)
    require(replay["roots"] == info["obligations"] == [f"C::Candidate::Parsed::{name}", "C::Candidate::verified"],
            "expected the checked fold and its definition")
    w, r = c["element_bits"], c["accumulator_bits"]
    require(type(w) is type(r) is int and w in (8, 16, 32, 64) and r in (8, 16, 32, 64)
            and w <= r == info["result_bits"], "bad widths")
    context = Context(name, w, r, Rule.parse(c["seed"], c["step"], r))
    files = {p: digest(folder / p) for p in ["receipt.json", "expanded.i", "loaded.hthr", "loaded.k1", "loaded/proof.k1"]}
    inputs = dict(files=files, function=name, definition_sha256=sha256(definition), target=info["target"],
                  element_bits=w, accumulator_bits=r, seed=c["seed"], step=c["step"])
    return context, inputs


def failed_proof(error):
    for line in error.splitlines():
        if "ring failed:" in line:
            return line[line.index("ring failed:"):]
    raise RuntimeError(f"unexpected proof error: {error[:600]}")


def edit(out, context, lines):
    top = context.header()
    template = out / "answers.hthr"
    template.write_text(top)
    rows, accepted, names = [], [], []
    with Session(template) as session:
        timings = session.open()
        print(f"Opened {context.name} in {timings['startup_us']/1e6:.3f} s. Ask for a seed, update.", flush=True)
        for i, line in enumerate(questions(lines), 1):
            started = perf_counter_ns()
            try:
                text, root, witness = context.buffer(line, i)
            except Unsupported as exc:
                rows.append(dict(query=line, status="invalid", reason=str(exc)))
                print(f"Invalid   {line}  ({exc})", flush=True)
                continue
            path = out / f"question{i}.hthr"
            path.write_text(top + text)
            row = session.submit(path)
            row.update(query=line, file=path.name, sha256=digest(path), wall_us=(perf_counter_ns() - started) // 1000)
            if row["status"] == "checked":
                row["root"] = root
                names.append(root)
                accepted.append(text)
                if witness:
                    row.update(status="refuted", witness=witness)
                    message = f"Refuted   {line}  on {witness['xs']}, C gave {witness['actual']}, formula gave {witness['proposed']}"
                else:
                    row.update(status="proved")
                    message = f"Proved    {line}"
            else:
                require(not witness, f"could not certify the witness, see {session.log}")
                row.update(status="unproved", reason=failed_proof(row.pop("error")))
                message = f"Unproved  {line}  ({row['reason']})"
            print(f"{message}  ({row['wall_us']/1000:.1f} ms)", flush=True)
            rows.append(row)
        require(rows, "no questions")
        export = None
        if names:
            timings["combined"], export = session.save(top + "\n".join(accepted))
    return template, rows, names, timings, export


def run(folder, out, lines):
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    context, inputs = snapshot(folder)
    out.mkdir(parents=True)
    for name in ["loaded.hthr", "expanded.i"]:
        (out / name).write_bytes((folder / name).read_bytes())
        require(digest(out / name) == inputs["files"][name], f"changed {name}")
    path, rows, names, timing, export = edit(out, context, lines)
    result = dict(inputs=inputs, timing=timing, questions=rows)
    if names:
        result.update(confirm(path, export, names, 40_000_000))
    for name, expected in inputs["files"].items():
        require(digest(folder / name) == expected, f"input changed during replay: {name}")
        if name in ("loaded.hthr", "expanded.i"):
            require(digest(out / name) == expected, f"copy changed during replay: {name}")
    for row in rows:
        if "file" in row:
            require(digest(out / row["file"]) == row["sha256"], "changed question")
    save(out / "report.json", result)
    return all(row["status"] == "proved" for row in rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="an import from read.py --load DIR --fold SEED STEP")
    cli.add_argument("--out", required=True, type=Path, help="a fresh folder for results")
    cli.add_argument("--ask", action="append", help="e.g. '7, 32 * acc + (x + acc)' (repeatable, default reads to EOF)")
    args = cli.parse_args()
    try:
        if not run(args.folder, args.out, args.ask):
            cli.exit(1, f"One or more formulas were refuted, unproved or invalid. See {args.out / 'report.json'}\n")
    except (OSError, RuntimeError, KeyError, ValueError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(2, f"{exc}\n")


if __name__ == "__main__":
    main()
