#!/usr/bin/env python3
"""Check libuv's bounded copy and test a scan and memmove edit across real builds."""

import argparse
import json
from pathlib import Path

from k1 import ROOT, require, verify_replay
from read import sha256
from strings_clients import run_builds
import strings_proof as proof


def run(opt):
    opt.out.mkdir(parents=True)
    path = opt.out / "receipt.json"
    report = {"status": "unchecked", "runs": {}}

    def save():
        path.write_text(json.dumps(report, indent=2) + "\n")

    save()
    for platform in ("linux", "windows"):
        build = getattr(opt, platform)
        if not build:
            continue
        result = {}
        folder = opt.out / platform
        folder.mkdir()
        cfg = argparse.Namespace(libuv=opt.libuv, build=build.resolve(), windows=platform == "windows",
                                 sysroot=opt.sysroot, out=folder)
        run_builds(cfg, result)
        report["runs"][platform] = result
        save()
    rows = proof.confirm(report)
    report["proof"] = proof.prove(opt.out, rows)
    if opt.controls:
        for platform, data in report["runs"].items():
            data["refused"] = proof.controls(opt.out / platform / "controls", data["providers"][0])
    require(sha256(proof.proposal(proof.confirm(report)).encode()) == report["proof"]["proposal_sha256"],
            "changed proposal")
    verify_replay(opt.out, "strings", report["proof"])
    report["status"] = "checked"
    save()
    for platform, data in report["runs"].items():
        counts = data["summary"]
        differences = sum(counts[k] for k in ("return_only", "memory_only", "both"))
        print(platform, len(data["clients"]), "links,", sum(c["calls"] for c in data["clients"]), "calls,",
              differences, "differences per pair,", counts["memory_only"], "in memory alone", flush=True)
    print(len(report["proof"]["pairs"]), "pairs of expanded originals proved,",
          len(rows), "exact replacement rules", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv source tree")
    cli.add_argument("--linux", type=Path, help="libuv.py --prove output for Linux")
    cli.add_argument("--windows", type=Path, help="libuv.py --prove output for Windows, executed under Wine")
    cli.add_argument("--sysroot", type=Path, help="MinGW sysroot for Windows Clang")
    cli.add_argument("--out", type=Path, required=True, help="new directory inside the Heather checkout")
    cli.add_argument("--controls", action="store_true", help="check rejection of changed inputs")
    opt = cli.parse_args()
    opt.out = opt.out.resolve()
    if Path.cwd() != ROOT or opt.out.exists() or not opt.out.is_relative_to(ROOT):
        cli.error("run from the Heather root with a new output directory in this tree")
    if not (opt.linux or opt.windows):
        cli.error("choose --linux, --windows or both")
    if bool(opt.windows) != bool(opt.sysroot):
        cli.error("pass --windows and --sysroot together")
    run(opt)


if __name__ == "__main__":
    main()
