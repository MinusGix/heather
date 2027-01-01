#!/usr/bin/env python3
"""Join four trusted lift_libuv.py runs to their source inventories by file and name.

This audits the receipts of previous replays. It never treats a name match
or a second read of the proof files as a new correctness proof.
"""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

from k1 import require
import lift
import lift_libuv as libuv


COMPILERS = ("gcc", "clang")
REPORT = ("binding", "section", "address", "extent", "length", "instructions", "fields",
          "changed_bytes", "relaxed", "proof", "entry", "bytes_sha256")


def receipts(folder):
    saved = json.loads((folder / "receipt.json").read_bytes())
    groups = {item["proof"] for item in saved["symbols"] if item["status"] == "decoded"}
    require(groups == set(saved["proofs"]), f"unaccounted proof in {folder}")
    for stem, proof in saved["proofs"].items():
        replay = proof["arena"]
        require(not proof["axioms"] and not replay["axioms"] and not replay["unfinished"]
                and not replay["dependent"] and replay["entries"] > 0, f"incomplete proof in {folder}")
        require(Path(stem).name == stem and stem.startswith("lifted")
                and libuv.digest(folder / (stem + ".hthr")) == proof["sha256"],
                f"changed proof module in {folder}")
    return len(groups)


def inventory(root, audit, run, target, cc):
    source = audit / cc / "audit" / "inventory.json"
    dest = run / f"{target}-{cc}"
    profile, group, units = libuv.inputs(root, source)
    require((profile, group) == ("mingw" if target == "windows" else "linux", "1 " + cc),
            f"unexpected inventory in {source}")
    options = SimpleNamespace(inventory=source, out=dest, resume=True, no_relax=False)
    paths = libuv.link(options, profile, group, [obj for _, (obj, _) in units])
    images = tuple(map(libuv.digest, paths))
    text, definitions = {}, set()
    stats = Counter(objects=len(units))
    for file, (obj, unit) in units:
        folder = dest / "objects" / file
        declared = {(file, f["function"]) for f in unit["definitions"]}
        definitions.update(declared)
        if not folder.exists():
            require(not lift.names(obj), f"missing results for {obj}")
            stats["empty"] += 1
            continue
        summary, rows = libuv.trusted(folder, file, obj, unit, *images)
        require(summary["status"] == "checked", f"incomplete run for {file}")
        stats["proofs"] += receipts(folder)
        for item in rows:
            key = (file, item["symbol"])
            require(key not in text and item["status"] == "decoded" and item["same_name"] == (key in declared),
                    f"ambiguous source match or missing proof for {key}")
            require((item["linked_sha256"], item["map_sha256"]) == images, f"changed link for {key}")
            text[key] = item
            stats.update({k: item[k] for k in ("length", "instructions", "fields", "changed_bytes", "relaxed")})
    stats.update(names=len(text), declarations=len(definitions), matches=len(definitions & text.keys()))
    print(target, cc, dict(stats), file=sys.stderr)
    return definitions, text


def compare(target, runs):
    (left, gcc), (right, clang) = runs
    declarations = left | right
    counts = Counter()
    for key in sorted(declarations | gcc.keys() | clang.keys()):
        file, symbol = key
        source = key in declarations
        if key in gcc and key in clang:
            result = "both"
        elif key in gcc:
            result = "gcc"
        elif key in clang:
            result = "clang"
        else:
            result = "neither"
        counts["source" if source else "extra", result] += 1
        row = dict(target=target, file="src/" + file, name=symbol, source=source, decoded=result)
        for cc, (names, text) in zip(COMPILERS, runs):
            row[cc + "_source"] = key in names
            if key in text:
                row.update({cc + "_" + k: text[key][k] for k in REPORT})
        yield row
    print(target, dict(counts), file=sys.stderr)


def baseline(surveys, rows, shared):
    """Relate the new ranges to the two earlier, deliberately narrower experiments."""
    def table(name):
        with (surveys / ("c-libuv-" + name + ".csv")).open(newline="") as fp:
            return list(csv.DictReader(fp))

    def identity(r):
        return r["profile"], r["build"], r["file"], r["symbol"], r["object_sha256"]

    old = table("decoded")
    require(Counter(map(identity, shared)) == Counter(map(identity, old)), "different unlinked sample")
    index = {(r["target"], r["file"], r["name"]): r for r in rows if r["source"]}
    previous = table("coverage")
    counts = Counter()
    for item in previous:
        key = item["target"].lower(), item["source"], item["function"]
        row = index.pop(key)
        for cc in COMPILERS:
            kind = ("body" if item[cc + "_theorem"] else
                    "frame only" if item[cc + "_frame_theorem"] else "unclassified")
            present = cc + "_entry" in row
            require(present == (item[cc + "_range"] != "No symbol"), f"changed symbol set for {key}")
            counts[kind, present] += 1
    require(not index, "new source definitions")
    print("Earlier unlinked sample", Counter(r["status"] for r in old), file=sys.stderr)
    print("Earlier body and frame proofs by current symbol availability", dict(counts), file=sys.stderr)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path)
    cli.add_argument("linux", type=Path, help="audit root containing {gcc,clang}/audit/inventory.json")
    cli.add_argument("windows", type=Path, help="same structure for MinGW-w64")
    cli.add_argument("runs", type=Path, help="trusted directories named {linux,windows}-{gcc,clang}")
    cli.add_argument("--compare", type=Path, help="also check the earlier tables in docs/surveys")
    args = cli.parse_args()
    labels = ["target", "file", "name", "source", "decoded"]
    labels.extend(cc + "_" + k for cc in COMPILERS for k in ("source", *REPORT))
    rows, shared = [], []
    try:
        for target, audit in (("linux", args.linux), ("windows", args.windows)):
            results = [inventory(args.libuv, audit, args.runs, target, cc) for cc in COMPILERS]
            rows.extend(compare(target, results))
            shared.extend(r for names, text in results for (file, _), r in text.items() if '/' not in file)
        if args.compare:
            baseline(args.compare, rows, shared)
    except (ValueError, KeyError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))
    writer = csv.DictWriter(sys.stdout, fieldnames=labels, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
