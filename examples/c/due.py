#!/usr/bin/env python3
"""Check the deadline calculation from two trusted libuv.py builds for one ABI.

Each input is an audit/inventory.json or extended/inventory.json. Keep its
translation units, objects and build directory in place. The optional edit
is in a fresh copy of each expansion. No project sources are changed.
"""

import argparse
import json
from pathlib import Path

from due_checks import controls
from due_clients import clients
from due_proof import proof, prove
from due_select import NAME, collect, edit
from k1 import ROOT, require, verify_replay
from read import sha256


def checked(folder, report):
    """Detect stale inputs and proof artifacts before using a result."""
    rows = report["builds"]
    require(len(rows) == 2 and rows[0]["abi"] == rows[1]["abi"]
            and rows[0]["source_sha256"] == rows[1]["source_sha256"]
            and ("edit" in rows[0]) == ("edit" in rows[1]), "inconsistent timer builds")
    for i, (row, driver) in enumerate(zip(rows, ("gcc", "clang"), strict=True)):
        ns = f"C::Object::Due::Build{i}"
        require(row["name"] == NAME and row["driver"] == driver and row["theorem"] == ns + "::Before::accepted"
                and sha256(Path(row["source"]).read_bytes()) == row["source_sha256"]
                and sha256(Path(row["inventory"]).read_bytes()) == row["inventory_sha256"], "changed inventory or C")
        if "edit" in row:
            base = row["baseline"]
            obj = Path(base["object"]).read_bytes()
            start = base["machine"]["offset"]
            code = bytes.fromhex("".join(row["machine"]["instructions"]))
            require(sha256(obj) == base["object_sha256"] and obj[start:start + len(code)] == code
                    and base["machine"]["instructions"] == row["machine"]["instructions"],
                    "changed control rebuild")
            interval = row["source_fields"]["spans"]["body"]
            require(edit(Path(row["expansion"]).read_bytes(), interval) == Path(row["edit"]["expansion"]).read_bytes(),
                    "unexpected difference outside the comparison")
            require(row["edit"]["theorem"] == ns + "::After::accepted" and row["equivalent"] == ns + "::equivalent"
                    and row["same_code"] == (row["machine"]["instructions"] == row["edit"]["machine"]["instructions"]),
                    "invalid comparison with the edited function")
        for unit in [row, *([row["edit"]] if "edit" in row else [])]:
            obj = Path(unit["object"]).read_bytes()
            expansion = Path(unit["expansion"]).read_bytes()
            require(unit["theorem"] and sha256(obj) == unit["object_sha256"]
                    and sha256(expansion) == unit["input_sha256"], "changed timer object or expansion")
            machine = unit["machine"]
            start = machine["offset"]
            code = bytes.fromhex("".join(machine["instructions"]))
            require(sha256(code) == machine["code_sha256"] and obj[start:start + len(code)] == code, "changed bytes")
            fields = unit["source_fields"]
            for key, interval in fields["spans"].items():
                require(sha256(expansion[slice(*interval)]) == fields["sha256"][key], "changed source interval")
    require(sha256(proof(rows).encode()) == report["proof"]["proposal_sha256"], "changed timer proof inputs")
    return verify_replay(folder, "due", report["proof"])


def run(opt):
    out = opt.out.resolve()
    out.mkdir(parents=True)
    builds = [collect(path, out / label, label, change=opt.edit)
              for label, path in (("gcc", opt.gcc), ("clang", opt.clang))]
    require(builds[0]["abi"] == builds[1]["abi"] and builds[0]["source_sha256"] == builds[1]["source_sha256"],
            "expected a common platform and source")
    if builds[0]["abi"] == "windows" and opt.clients:
        require(opt.sysroot and opt.sysroot.is_dir(), "supply MinGW --sysroot for Windows clients")
    for row in builds:
        fields = row["measurement"]["values"]
        print(row["profile"], row["preprocess"][0], "deadline, pointer and clock offsets", fields[2::7],
              row["machine"]["effect"], flush=True)
        if opt.edit:
            row["same_code"] = row["machine"]["instructions"] == row["edit"]["machine"]["instructions"]
            print("Strict guard", row["edit"]["machine"]["effect"], "same code", row["same_code"], flush=True)
    report = dict(builds=builds, proof=prove(out, builds))
    checked(out, report)
    (out / "due.json").write_text(json.dumps(report, indent=2) + "\n")
    if opt.controls:
        results = controls(out / "controls", builds[0])
        (out / "checks.json").write_text(json.dumps(results, indent=2) + "\n")
    if opt.clients:
        observed = clients(out / "clients", builds, opt.sysroot)
        (out / "clients.json").write_text(json.dumps(observed, indent=2) + "\n")
    print("Checked", NAME, "in", 4 if opt.edit else 2, "objects")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--gcc", required=True, type=Path, help="GCC inventory")
    cli.add_argument("--clang", required=True, type=Path, help="Clang inventory")
    cli.add_argument("--out", required=True, type=Path, help="fresh output directory")
    cli.add_argument("--edit", action="store_true", help="also recompile and prove the strict comparison")
    cli.add_argument("--controls", action="store_true", help="check that deliberate mismatches are refused")
    cli.add_argument("--clients", action="store_true", help="link each caller and test the resulting native images")
    cli.add_argument("--sysroot", type=Path, help="MinGW target root for Clang when testing Windows clients")
    opt = cli.parse_args()
    require(Path.cwd() == ROOT and not opt.out.exists(), "run at the project root with a new output directory")
    run(opt)


if __name__ == "__main__":
    main()
