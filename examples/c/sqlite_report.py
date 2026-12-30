"""Build a local comparison from two trusted outputs of sqlite.py --prove.

Validate the saved measurements against the current files and proof inputs.
The proof itself is checked by sqlite.py, not here.
"""

import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import HERE, require
from read import sha256
from sqlite import key, module, source, table
from sqlite_build import PIN, frame_values
from sqlite_ranges import PUT, measure


def load(folder, target):
    report = json.loads((folder / "receipt.json").read_bytes())
    rows = report["measurements"]
    expected = list(product(("default", "bundle"), ("gcc", "clang")))
    require([(row["mode"], row["driver"]) for row in rows] == expected, "missing or reordered measurements")
    proof = report.get("checked")
    require(proof and proof["axioms"] == 0 and proof["declarations"] > 0, "expected a checked build")
    replay = proof["arena"]
    require(replay["entries"] and not (replay["axioms"] or replay["unfinished"] or replay["dependent"]),
            "incomplete arena proof")
    path = folder / "frames.hthr"
    require(sha256(path.read_bytes()) == proof["module_sha256"] and path.read_text() == module(rows, folder),
            "proof inputs changed")
    require(sha256(path.with_suffix(".k1").read_bytes()) == proof["wire_sha256"], "changed replay file")
    for row in rows:
        require(row["profile"] == target and row["source"] == PIN, "different source or profile")
        require(row["theorem"] == "C::SQLite::" + key(row) + "_all", "different theorem")
        dest = folder.resolve() / row["mode"] / row["driver"]
        unit, = json.loads((dest / "audit/inventory.json").read_bytes())
        require(unit["source_sha256"] == PIN["sqlite3.c"] and
                len(unit["definitions"]) == row["definitions"] and
                sum(bool(f["symbol"]) for f in unit["definitions"]) == row["same_name"], "stale inventory")
        require(row["frames"] == frame_values((dest / "result.txt").read_text()), "WAL data changed")
        require(row["probe"]["accepted"] and
                sha256((dest / "unit.i").read_bytes() + b"\n" + (HERE / "sqlite_probe.inc").read_bytes()) ==
                row["probe"]["input_sha256"], "missing layout evidence")
        win = target == "mingw"
        build = SimpleNamespace(target=target, compiler=row["driver"], mode=row["mode"],
                                obj=dest / ("sqlite3.obj" if win else "sqlite3.o"),
                                exe=dest / ("client.exe" if win else "client"))
        actual = measure(build, unit, (dest / "unit.i").read_bytes(), {})
        require(all(row[k] == v for k, v in json.loads(json.dumps(actual)).items()), "measurement changed")
        # Keep the offline report self-contained. No checkout paths or external assets.
        item = {k: row[k] for k in ("profile", "mode", "driver", "compiler", "symbol", "length", "address",
                                    "instructions", "frames", "theorem", "definitions", "same_name")}
        item.update({"body": source(row, folder, PUT).decode(), "pair": source(row, folder, "pair").decode(),
                     "hash": row["image"]["sha256"], "entries": replay["entries"]})
        yield row, item


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path)
    cli.add_argument("windows", type=Path)
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    opt = cli.parse_args()
    try:
        data = [*load(opt.linux, "linux"), *load(opt.windows, "mingw")]
        require(len({r["pair"] for _, r in data}) == 1 and len({r["body"] for _, r in data}) == 2,
                "expected the same call sites and two definitions")
        payload = json.dumps([r for _, r in data]).replace("<", "\\u003c")
        html = (HERE / "sqlite_report.html").read_text().replace("/*MEASUREMENTS*/[]", payload)
        opt.out.mkdir(parents=True)
        (opt.out / "index.html").write_text(html)
        table([r for r, _ in data], opt.out / "frames.csv")
        print("Measured eight matching entry prefixes. See", opt.out / "index.html")
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
