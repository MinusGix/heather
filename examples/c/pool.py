#!/usr/bin/env python3
"""Check libuv's allocator wrappers with a bounded single-client allocator.

Supply the trusted libuv.py build root for one ABI. This command builds
and runs all four combinations of library and callback compiler, then
proves the source and linked results for that target in one module.
"""

import argparse
import json
from pathlib import Path
import subprocess

from k1 import ROOT, check, heather, require, verify_replay
from libuv import Build
from pool_build import FILES, build, link
from pool_checks import controls
from pool_proof import proof
from read import sha256


def verify(out, report):
    require(report["header"] == sha256((FILES / "banks.h").read_bytes()), "allocator header changed")
    names = ("gcc", "clang")
    require(list(report["inputs"]) == list(names), "missing compiler")
    require([(r["library"], r["allocator"]) for r in report["images"]] == [(x, y) for x in names for y in names],
            "inconsistent client list")
    for b in report["inputs"].values():
        lib = b["library"]
        for k in ("object", "inventory", "archive"):
            require(sha256(Path(lib[k]).read_bytes()) == lib[k + "_sha256"], "libuv " + k + " changed")
        require(sha256(Path(lib["unit"]).read_bytes()) == lib["source_sha256"], "libuv source changed")
        require(sha256((out / lib["driver"] / "unit.i").read_bytes()) == lib["expansion_sha256"],
                "libuv expansion changed")
        for k in ("caller", "allocator"):
            item = b[k]
            for path, digest in (("expanded", "input"), ("object", "object"), ("source", "source")):
                require(sha256(Path(item[path]).read_bytes()) == item[digest + "_sha256"], f"changed {k} {path}")
    for item in report["images"]:
        data = (out / (item["library"] + "_" + item["allocator"] + ".txt")).read_bytes()
        require(sha256(data) == item["trials_sha256"] and data.decode().splitlines() == [item["trials"]],
                "changed client results")
    require(sha256(proof(out, report).encode()) == report["proposal_sha256"], "changed linked proof inputs")
    return verify_replay(out, "allocator", report["proof"])


def prove(out, report):
    path = out / "allocator.hthr"
    wire = path.with_suffix(".k1")
    text = proof(out, report)
    report["proposal_sha256"] = sha256(text.encode())
    path.write_text(text)
    heather("fmt", "--write", "--quiet", path, seconds=600)
    replay = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    report["proof"] = {**replay, "sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
    entries = verify(out, report)
    print("Checked four clients in", entries, "entries", flush=True)


def run(opt):
    out = opt.out.resolve()
    out.mkdir(parents=True)
    profile = "mingw" if opt.windows else "linux"
    config = argparse.Namespace(libuv=opt.libuv, out=opt.build, windows=opt.windows, sysroot=opt.sysroot)
    drivers = [Build(config, flag) for flag in (False, True)]
    report = {"header": sha256((FILES / "banks.h").read_bytes())}
    report["inputs"] = {b.name: build(b, out, profile) for b in drivers}
    report["images"] = [link(c, a, report["inputs"], out) for c in drivers for a in drivers]
    receipt = out / "allocator.json"
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    prove(out, report)
    receipt.write_text(json.dumps(report, indent=2) + "\n")
    if opt.controls:
        report["controls"] = controls(out / "controls", report)
        receipt.write_text(json.dumps(report, indent=2) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="same trusted libuv 1.52.1 checkout as libuv.py")
    cli.add_argument("build", type=Path, help="libuv.py output directory with gcc and clang")
    cli.add_argument("--windows", action="store_true", help="use a Windows x64 build and Wine")
    cli.add_argument("--sysroot", type=Path, help="the MinGW sysroot used by Clang")
    cli.add_argument("--out", type=Path, required=True, help="new output directory")
    cli.add_argument("--controls", action="store_true")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        require(opt.windows == (opt.sysroot is not None), "supply --windows and --sysroot together")
        run(opt)
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
