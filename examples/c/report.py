#!/usr/bin/env python3
"""Make a portable, searchable GCC and Clang comparison from paired audit inventories.

Use trusted inventories. Verify that the main files, objects, proof wires
and linked string images are still present and match the recorded hashes.
The certificates and replay results come from the audits.
"""

import argparse
from collections import Counter
import csv
from functools import lru_cache
import json
from pathlib import Path

import audit
import matrix
from read import sha256


@lru_cache(maxsize=None)
def digest(path):
    return sha256(path.read_bytes())


def evidence(fn):
    cert = fn["certificate"]
    attempt = fn["attempt"]
    check = cert["verification"]
    arena = check["arena"]
    if check["axioms"] or arena["axioms"] or arena["unfinished"] or arena["dependent"]:
        raise ValueError(f"incomplete proof for {fn['function']}")
    if "proof" in attempt:
        wire = Path(attempt["proof"]).with_suffix(".k1")
    else:
        wire = Path(attempt.get("accessors", attempt)["path"]) / "proof.k1"
    if digest(wire) != cert["wire_sha256"]:
        raise ValueError(f"changed replay file for {fn['function']}")
    if "link" in attempt:
        link = attempt["link"]
        if digest(Path(link["image"])) != link["sha256"]:
            raise ValueError(f"changed linked image for {fn['function']}")
    return cert["theorem"], arena["entries"]


def describe(unit, fn):
    if not fn:
        return {"status": "No definition", "range": "Absent"}
    sym = fn["symbol"] or {}
    item = {"status": audit.status(fn), "range": "No range" if sym else "No symbol"}
    if "basis" in sym:
        item.update(range=str(sym["size"]), basis=sym["basis"])
    attempt = fn.get("attempt", {})
    if "certificate" in fn:
        theorem, entries = evidence(fn)
        item.update(theorem=theorem, entries=entries)
        if attempt["rule"] == "conversion":
            item["operation"] = {
                "load_negate": "Reads 8 bytes and negates the low 32 bits",
                "subtract_low": "Reads 4 bytes and subtracts them from zero",
                "load": "Reads 4 bytes as the return bits",
            }[attempt["form"]]
        if "file_offset" in sym:
            start = sym["file_offset"]
            code = Path(unit["object"]).read_bytes()[start:start + sym["size"]]
            if sha256(code) != sym["raw_sha256"]:
                raise ValueError("the measured instructions changed")
            item["code"] = code.hex(" ")
        if "selection" in attempt:
            field, values = attempt["selection"], attempt["values"]
            item["member"] = f'{field["record"]}.{field["field"]} at offset {values[2]} in {values[0]} bytes'
    else:
        if "outside" in attempt:
            item["reason"] = attempt["outside"]
        elif "outside" in fn:
            item["reason"] = matrix.observation(fn)
    return item


def rows(root, gcc, clang):
    left, right = (matrix.indexed(json.loads(path.read_bytes())) for path in (gcc, clang))
    targets = {u["profile"] for side in (left, right) for u, _ in side.values()}
    if len(targets) != 1:
        raise ValueError("each pair needs one common target")
    target = {"linux": "Linux", "mingw": "Windows"}[targets.pop()]
    for path in sorted(left.keys() | right.keys()):
        a, one = left.get(path, (None, {}))
        b, two = right.get(path, (None, {}))
        if a and b and a["source_sha256"] != b["source_sha256"]:
            raise ValueError(f"different source revisions for {path}")
        for name in sorted(one.keys() | two.keys()):
            f, g = one.get(name), two.get(name)
            match = matrix.classify(f["symbol"], g["symbol"]) if f and g else "absent"
            yield {"target": target, "source": str(Path(path).relative_to(root)), "function": name,
                   "comparison": match, "gcc": describe(a, f), "clang": describe(b, g)}


def write(out, title, cases):
    out.mkdir(parents=True)
    headings = ["target", "source", "function", "comparison"]
    keys = ["status", "range", "basis", "code", "theorem"]
    with (out / "functions.csv").open("w", newline="") as fp:
        writer = csv.writer(fp, lineterminator="\n")
        writer.writerow(headings + [side + "_" + k for side in ("gcc", "clang") for k in keys])
        for row in cases:
            writer.writerow([row[k] for k in headings] +
                            [row[side].get(k) for side in ("gcc", "clang") for k in keys])
    data = json.dumps({"title": title, "rows": cases}, ensure_ascii=True, separators=(",", ":"))
    template = Path(__file__).with_suffix(".html").read_text()
    (out / "index.html").write_text(template.replace("<!--INVENTORY-->", data.replace("<", "\\u003c")))
    for platform in sorted({c["target"] for c in cases}):
        lines = [c for c in cases if c["target"] == platform]
        proofs = [sum("theorem" in row[side] for row in lines) for side in ("gcc", "clang")]
        print(platform, len(lines), "rows, checked", *proofs, Counter(c["comparison"] for c in lines))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pair", nargs=2, type=Path, action="append", required=True,
                     metavar=("GCC", "CLANG"), help="two inventory.json files for one target")
    cli.add_argument("--source-root", type=Path, required=True)
    cli.add_argument("--title", default="C function comparison")
    cli.add_argument("--out", type=Path, required=True, help="new directory for functions.csv and index.html")
    opt = cli.parse_args()
    try:
        cases = [row for pair in opt.pair for row in rows(opt.source_root.resolve(), *pair)]
        if not cases or len({(c["target"], c["source"], c["function"]) for c in cases}) != len(cases):
            raise ValueError("expected nonempty, unique target, path and function combinations")
        write(opt.out, opt.title, cases)
    except (OSError, KeyError, ValueError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
