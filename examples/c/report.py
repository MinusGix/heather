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
from supplements import Supplements, show_code


@lru_cache(maxsize=None)
def digest(path):
    return sha256(path.read_bytes())


def evidence(fn):
    cert = fn["certificate"]
    attempt = fn["attempt"]
    check = cert["verification"]
    arena = check["arena"]
    if (check["axioms"] or arena["axioms"] or arena["unfinished"] or arena["dependent"]
            or arena["entries"] <= 0):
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


def rows(root, gcc, clang, extra=None):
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
            symbols = {s: fn["symbol"] for s, fn in (("gcc", f), ("clang", g)) if fn}
            row = {"target": target, "source": str(Path(path).relative_to(root)), "function": name,
                   "gcc": describe(a, f), "clang": describe(b, g)}
            if extra:
                for unit, fn, side in ((a, f, "gcc"), (b, g, "clang")):
                    if fn:
                        extra.attach(unit, fn, row[side])
                        if row[side].get("basis") == "checked REL32 span":
                            # Clang can omit .pdata even for a large function with tables.
                            raw = bytes.fromhex(row[side]["code"])
                            symbols[side] = dict(fn["symbol"], size=len(raw), raw_sha256=sha256(raw))
                        if extra.show and ("theorem" in row[side] or "frame" in row[side]):
                            show_code(unit, fn, row[side])
            row["comparison"] = matrix.classify(symbols["gcc"], symbols["clang"]) if f and g else "absent"
            yield row


def write(out, title, cases, errors=None):
    out.mkdir(parents=True)
    headings = ["target", "source", "function", "comparison"]
    keys = ["status", "range", "basis", "code", "theorem"]
    if any("theorem" in c[side] and "operation" in c[side] or "frame" in c[side]
           for c in cases for side in ("gcc", "clang")):
        keys += ["operation", "frame", "frame_code", "frame_file", "frame_theorem"]
    with (out / "functions.csv").open("w", newline="") as fp:
        writer = csv.writer(fp, lineterminator="\n")
        writer.writerow(headings + [side + "_" + k for side in ("gcc", "clang") for k in keys])
        for row in cases:
            writer.writerow([row[k] for k in headings] +
                            [row[side].get(k) for side in ("gcc", "clang") for k in keys])
    data = json.dumps({"title": title, "rows": cases, "errors": errors}, ensure_ascii=True, separators=(",", ":"))
    template = Path(__file__).with_suffix(".html").read_text()
    (out / "index.html").write_text(template.replace("<!--INVENTORY-->", data.replace("<", "\\u003c")))
    for platform in sorted({c["target"] for c in cases}):
        lines = [c for c in cases if c["target"] == platform]
        proofs = [sum("theorem" in row[side] for row in lines) for side in ("gcc", "clang")]
        print(platform, len(lines), "rows, checked", *proofs, Counter(c["comparison"] for c in lines))
        if "frame" in keys:
            counts = Counter(("both" if "frame" in s else "body") if "theorem" in s
                             else ("frame" if "frame" in s else "neither")
                             for row in lines for s in (row["gcc"], row["clang"]) if s["range"] != "Absent")
            print(platform, "body proof and separate frame proof per definition", dict(counts))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pair", nargs=2, type=Path, action="append", required=True,
                     metavar=("GCC", "CLANG"), help="two inventory.json files for one target")
    cli.add_argument("--source-root", type=Path, required=True)
    cli.add_argument("--title", default="C function comparison")
    cli.add_argument("--frames", type=Path, action="append", default=[], help="frames.json from the same objects")
    cli.add_argument("--flags", type=Path, action="append", default=[], help="flags.py receipt for these frames")
    cli.add_argument("--aggregate", type=Path, action="append", default=[], help="aggregate.py receipt")
    cli.add_argument("--updates", type=Path, action="append", default=[], help="updates.py receipt for these frames")
    cli.add_argument("--due", type=Path, action="append", default=[], help="due.py receipt for these objects")
    cli.add_argument("--scalars", type=Path, action="append", default=[], help="scalar.py receipt for total functions")
    cli.add_argument("--dispatch", type=Path, action="append", default=[], help="dispatch.py receipt for Windows")
    cli.add_argument("--error-profiles", type=Path, help="error_profiles.py comparison of Linux and Windows calls")
    cli.add_argument("--show-code", action="store_true",
                     help="include checked C definitions and objdump readings in the offline page")
    cli.add_argument("--out", type=Path, required=True, help="new directory for functions.csv and index.html")
    opt = cli.parse_args()
    try:
        extra = Supplements(opt.frames, opt.flags, opt.aggregate, opt.show_code, opt.updates, opt.due, opt.scalars,
                            opt.dispatch)
        cases = [row for pair in opt.pair for row in rows(opt.source_root.resolve(), *pair, extra)]
        extra.complete()
        if not cases or len({(c["target"], c["source"], c["function"]) for c in cases}) != len(cases):
            raise ValueError("expected nonempty, unique target, path and function combinations")
        errors = None
        if opt.error_profiles:
            from error_report import examples
            errors = examples(opt.error_profiles, opt.scalars, opt.dispatch)
        write(opt.out, opt.title, cases, errors)
    except (OSError, RuntimeError, KeyError, TypeError, ValueError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
