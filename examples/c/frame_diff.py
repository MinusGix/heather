#!/usr/bin/env python3
"""Compare per-symbol obligations in two frame.py reports.

Joining by external name locates comparisons. It cannot establish
identity of source, types, build environment or linked addresses.
"""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from k1 import require


def index(report, root=None):
    data = json.loads(report.read_bytes())
    result = {}
    for item in data["files"]:
        path = Path(item["file"])
        if root is not None and not path.is_relative_to(root.resolve()):
            continue
        require(not item.get("unavailable"), f"cannot compare {path}: {item.get('unavailable')}")
        for entry in item["symbols"]:
            name = entry["name"]
            require(name not in result, f"ambiguous {name} in {report}, select one build root")
            if entry["status"] == "frame checked":
                proof = data["proofs"][entry["proof"]]
                replay = proof["arena"]
                require(not any((proof["axioms"], replay["axioms"], replay["unfinished"], replay["dependent"]))
                        and replay["entries"] > 0, f"incomplete record for {name}")
            result[name] = {**entry, "object": path.name, "abi": item.get("abi", "")}
    require(result, f"no symbols selected from {report}")
    return result


def footprint(row):
    if row is None:
        return {"status": "absent"}
    fields = {"status": row["status"], "object": row["object"], "reason": row.get("reason", ""),
              "abi": row["abi"], "offset": row["offset"]}
    if row["status"] != "frame checked":
        return fields
    access = row["writes"] or row["reads"]
    value = row["writes"]["value"] if row["writes"] else ""
    if value in ("rsi", "rdx"):
        value = "second argument"
    return {**fields, "access": "write" if row["writes"] else "read" if access else "stack only",
            "argument_offset": access["offset"] if access else "", "bytes": access["size"] if access else "",
            "value": value, "features": " ".join(row["features"]), "code": row["data"],
            "proof": row["proof"] + "." + row["entry"]}


def compare(left, right):
    for name in sorted(set(left) | set(right)):
        a, b = footprint(left.get(name)), footprint(right.get(name))
        if "code" not in a or "code" not in b:
            verdict = "incomplete"
        else:
            different = [key for key in ("abi", "access", "argument_offset", "bytes", "value", "features")
                         if a[key] != b[key]]
            verdict = " ".join(different) or "same frame"
        same = (a["code"] == b["code"]) if "code" in a and "code" in b else ""
        yield {"name": name, "difference": verdict, "same_bytes": same,
               **{"left_" + k: v for k, v in a.items()}, **{"right_" + k: v for k, v in b.items()}}


def table(path, rows):
    columns = list(dict.fromkeys(k for row in rows for k in row))
    with path.open("x", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("left", type=Path)
    cli.add_argument("right", type=Path)
    cli.add_argument("--left-root", type=Path, help="select only inputs under this path in the left report")
    cli.add_argument("--right-root", type=Path, help="select only inputs under this path in the right report")
    cli.add_argument("--out", type=Path, required=True, help="new CSV")
    opt = cli.parse_args()
    try:
        rows = list(compare(index(opt.left, opt.left_root), index(opt.right, opt.right_root)))
        table(opt.out, rows)
        print(len(rows), "names", dict(Counter(r["difference"] for r in rows)))
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
