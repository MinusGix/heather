#!/usr/bin/env python3
"""Check whole proof buffers against fixed imports. Compare independent exports."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess

from k1 import HEATHER, HERE, ROOT, check, heather, require
from lift_libuv import digest, save

EXAMPLES = Path(HEATHER).parent / "examples"


def session(template, paths, out=None):
    """Check every line of the reply, including the request numbers."""
    cmd = ["scripts/capped", EXAMPLES / "proof_edit", template]
    if out:
        cmd.extend(["--out", out])
    lines = subprocess.run(cmd, input="".join(f"{p}\n" for p in paths), check=True, text=True,
                           env={**os.environ, "CPU_SECONDS": "1800"}, stdout=subprocess.PIPE).stdout.splitlines()
    require(len(lines) == len(paths) + 1, "missing reply")
    start, shared, setup = lines[0].split("\t")
    require(start == "ready" and int(shared) > 0, lines[0])
    values = []
    for i, line in enumerate(lines[1:], 1):
        ok, index, slots, elapsed = line.split("\t")
        require(ok == "checked" and int(index) == i and int(slots) > 0, line)
        values.append(dict(slots=int(slots), microseconds=int(elapsed)))
    return dict(imports=int(shared), startup_us=int(setup), buffers=values)


def slice_proof(path, wire, roots, allow_partial, *, ref_fuel=200_000_000):
    dst = path.with_suffix("")
    subprocess.run(["scripts/capped", EXAMPLES / "proof_slice", path, wire, dst, *roots],
                   check=True, env={**os.environ, "CPU_SECONDS": "600"})
    proof = dst / "proof.k1"
    with (dst / "slots.tsv").open() as table:
        names = [row["declaration"] for row in csv.DictReader(table, delimiter="\t")]
    require(set(roots) <= set(names), roots)
    record = dict(roots=roots, bytes=proof.stat().st_size, sha256=digest(proof))
    for mode, args in [("arena", ["--arena", "--fuel", "3000000000"]), ("ref", ["--fuel", str(ref_fuel)])]:
        if mode == "ref" and allow_partial:
            args.append("--partial")
        try:
            checked = json.loads(heather("replay", "--json", *args, proof, capture=True, seconds=600))
        except subprocess.CalledProcessError as error:
            # Even a strict refusal reports the first exhausted declarations.
            # Point at them rather than blaming clients whose imports failed.
            if error.stdout and error.stdout.lstrip().startswith("{"):
                failure = json.loads(error.stdout)
                blockers = [names[i] for i in failure.get("unfinished", []) if 0 <= i < len(names)]
                if blockers:
                    raise RuntimeError(f"{mode} replay incomplete at {', '.join(blockers)}") from error
            raise
        require(checked["mode"] == mode and checked["entries"] == len(names) and not checked["axioms"], checked)
        incomplete = checked["unfinished"] + checked["dependent"]
        if incomplete:
            require(allow_partial and mode == "ref", checked)
            checked["incomplete_names"] = [names[i] for i in incomplete]
            print("  incomplete reference replay", checked["incomplete_names"], flush=True)
        record[mode] = checked
    return record


def examples():
    """Share exactly the imports, definitions and seven theorem statements."""
    def client(name):
        return (HERE / "tactic" / f"{name}.hthr").read_text().replace("import self::", "import examples::c::tactic::")

    # The eighth theorem uses narrowing. Only the bit-vector tactic applies.
    words, n = re.subn(r"    theorem narrow:.*?\n\n", "", client("bytes"))
    require(n == 1 and words.count("by c_identity") == 7, "changed byte obligations")
    yield "words", {"normalize": words, "bits": words.replace("by c_identity", "λ i => by c_byte(i)")}
    for kind, file in [("source", "objects"), ("layout", "fields"), ("machine", "tests"), ("effects", "batches")]:
        yield kind, {kind: client(file)}


def assignments():
    """Hold the imported facts and the exact heap theorem fixed across all three buffers."""
    head = """import examples::c::writes::inferred;
import examples::c::tactic::compiled;
import std::core::option;
import std::data::list::list;

namespace C::Source::Init::Test {
"""
    clients = {}
    statement = None
    for key, module, goal in [("direct", "client", "init"), ("explicit", "reuse", "reused"),
                              ("derived", "inferred", "inferred")]:
        source = (HERE / "writes" / f"{module}.hthr").read_text()
        start = f"    theorem {goal}("
        require(source.count(start) == 1, goal)
        proof = source.split(start)[1].split("\n    }")[0]
        claim, body = proof.split(" {\n", 1)
        require((statement is None or claim == statement) and "by c_" in body, goal)
        statement = claim
        clients[key] = head + "    theorem experiment(" + proof + "\n    }\n}\n"
    return clients


def timed_buffers(dest, clients, rounds, *, ref_fuel=200_000_000):
    paths = {}
    template = dest / "imports.hthr"
    for name, text in clients.items():
        head = text[:text.index("namespace ")]
        require(not template.exists() or template.read_text() == head, "different imports")
        template.write_text(head)
        paths[name] = dest / f"{name}.hthr"
        paths[name].write_text(text)
    # No export during timing. Set aside the first sample per variant. Rotate
    # order so no implementation always goes first in a measured round.
    order = list(paths)
    sequence = list(order)
    for i in range(rounds):
        shift = (i + 1) % len(order)
        sequence.extend(order[shift:] + order[:shift])
    trial = session(template, [paths[k] for k in sequence])
    client = {}
    for key, row in zip(sequence, trial.pop("buffers"), strict=True):
        stats = client.setdefault(key, dict(slots=row["slots"], times_us=[]))
        require(row["slots"] == stats["slots"], key)
        stats["times_us"].append(row["microseconds"])
    for key, stats in client.items():
        stats["first_us"] = stats["times_us"].pop(0)
        stats["median_us"] = median(stats["times_us"])
        print(f"{key}   {rounds} rounds   median {stats['median_us'] / 1000:.3f} ms", flush=True)
    # Repeat once with export, linking a full proof in a different process.
    published = session(template, list(paths.values()), dest / "export")
    require(published["imports"] == trial["imports"], "changed imports")
    for i, (key, path) in enumerate(paths.items(), 1):
        text = clients[key]
        prefix = re.search(r"^namespace ([\w:]+)", text, re.M).group(1)
        roots = [f"{prefix}::{s}" for s in re.findall(r"^    theorem (\w+)", text, re.M)]
        wire = path.with_suffix(".k1")
        full = check(path, wire=wire, seconds=600, arena_fuel=3_000_000_000)
        export = dest / "export" / f"{i}.k1"
        require(export.read_bytes() == wire.read_bytes(), f"wire mismatch {key}")
        require(full["arena"]["entries"] == trial["imports"] + client[key]["slots"], key)
        client[key].update(full, sha256=digest(path), wire_sha256=digest(wire),
                           slice=slice_proof(path, wire, roots, key == "bits", ref_fuel=ref_fuel))
    return dict(trial, clients=client)


def pairs(dest, study):
    """Use a different input in every request. Verify each unique pair."""
    from byte_proof import IMPORTS, inspect, proposal

    sources, objects, pairs, rows, fingerprint = inspect(study)
    src, obj = list(sources), list(objects)
    template = dest / "imports.hthr"
    template.write_text(IMPORTS[:IMPORTS.index("namespace ")])
    paths = []
    for k, (i, j) in enumerate(pairs):
        path = dest / f"edit{k}.hthr"
        path.write_text(proposal({src[i]: 0}, {obj[j]: 0}, {(0, 0): 0}))
        paths.append(path)
    trial = session(template, paths)
    for k, row in enumerate(trial["buffers"]):
        row.update(aggregate_theorem=f"C::ByteStudy::pair{k}", sha256=digest(paths[k]))
    times = [r["microseconds"] for r in trial["buffers"]]
    print(f"{len(times)} different pairs   median {median(times) / 1000:.3f} ms", flush=True)
    return dict(trial, study_sha256=fingerprint, builds=len(rows), median_us=median(times))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new directory in the checkout")
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--byte-study", type=Path, help="also check all distinct optimized pairs in this run")
    parser.add_argument("--assignments-only", action="store_true",
                        help="compare the three field proofs, including the slow direct reference replay")
    args = parser.parse_args()
    require(Path.cwd() == ROOT and args.out.resolve().is_relative_to(ROOT), "run inside the checkout root")
    require(args.rounds > 0, "positive rounds required")
    args.out.mkdir()
    record = {}
    studies = [("assignments", assignments())] if args.assignments_only else examples()
    for name, clients in studies:
        dest = args.out / name
        dest.mkdir()
        fuel = 4_500_000_000 if args.assignments_only else 200_000_000
        record[name] = timed_buffers(dest, clients, args.rounds, ref_fuel=fuel)
        record[name]["ref_fuel"] = fuel
    if args.byte_study:
        dst = args.out / "pairs"
        dst.mkdir()
        record["pairs"] = pairs(dst, args.byte_study)
    save(args.out / "report.json", record)


if __name__ == "__main__":
    main()
