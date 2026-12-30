#!/usr/bin/env python3
"""Check returns, register preservation and memory access for existing ELF or COFF objects."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import struct
import sys

from audit import symbols
from compile_commands import Unsupported
import footprint as fp
from k1 import ROOT, check, heather, require
import object_tables
from read import sha256


def files(roots):
    seen = set()
    for root in roots:
        paths = sorted(p for p in root.rglob("*") if p.suffix in (".o", ".obj")) if root.is_dir() else [root]
        for p in paths:
            path = p.resolve(strict=True)
            if path not in seen:
                yield path
                seen.add(path)


def proposals(path, label, selected):
    data = path.read_bytes()
    info = {"file": str(path), "sha256": sha256(data), "symbols": []}
    rows = info["symbols"]
    jobs = []
    try:
        table = symbols(path)
        for key, sym in table.items():
            if sym["binding"] == "T" and (selected is None or key == selected):
                rows.append({"name": key, "offset": sym["offset"], "size": sym["size"], "status": "no verdict"})
        if not rows:
            return info, jobs
        if data.startswith(b"\x7fELF\x02\x01"):
            abi, directory = "sysv", object_tables.elf(data)
        elif data.startswith(b"\x64\x86"):
            abi, directory = "windows", object_tables.coff(data)
        else:
            raise Unsupported("expected x64 ELF or COFF")
        info["abi"] = abi
        start, size = directory[2:4]
        disassembly = fp.hints(path)
    except (ValueError, KeyError, IndexError, struct.error, subprocess.CalledProcessError) as e:
        info["unavailable"] = str(e)
        for row in rows:
            row["reason"] = str(e)
        return info, jobs
    require(path.read_bytes() == data, "object changed during inspection")
    for row in rows:
        name, pc = row["name"], row["offset"]
        try:
            if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name):
                raise Unsupported("other symbol spelling")
            length = row["size"]
            if abi == "windows":
                # COFF has no ELF st_size. Do not run through a neighboring
                # symbol. Prove the prefix from this key through its RET.
                length = min([size, *(m["offset"] for m in table.values() if m["offset"] > pc)]) - pc
            if length and (pc + length > size or length < 0):
                raise Unsupported("outside .text")
            plan = fp.candidate(disassembly, abi, pc, length)
            if data[start + pc:start + pc + len(plan.data)] != plan.data:
                raise Unsupported("instruction hints differ from .text")
        except Unsupported as e:
            row["reason"] = str(e)
            continue
        field = {"register": "rdi" if abi == "sysv" else "rcx", "offset": plan.delta, "size": plan.size}
        row.update(status="unchecked", data=plan.data.hex(), offset_in_file=start + pc,
                   reads=field if plan.size and plan.write is None else None,
                   writes={**field, "value": plan.write} if plan.write is not None else None,
                   features=["cmov"] if plan.cmov else [], entry=f"{label}::Entry{len(jobs)}")
        jobs.append((name, pc, plan))
    return info, jobs


def prove(out, name, calls):
    blocks = [fp.IMPORTS]
    for label, info, jobs in calls:
        data = Path(info["file"]).read_bytes()
        require(sha256(data) == info["sha256"], "object changed before proof")
        blocks.append(fp.part(label, data, jobs, info["abi"]))
    claim = out / (name + ".hthr")
    wire = claim.with_suffix(".k1")
    claim.write_text("\n\n".join(blocks))
    heather("fmt", "--write", "--quiet", claim, seconds=600)
    receipt = check(claim, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    return {**receipt, "certificate_sha256": sha256(claim.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}


def save(folder, report):
    statuses = Counter(s["status"] for item in report["files"] for s in item["symbols"])
    report["counts"] = dict(statuses)
    (folder / "frames.json").write_text(json.dumps(report, indent=2) + "\n")


def certify(out, name, group, report):
    """Keep a failed proposal from hiding results for unrelated symbols."""
    try:
        proof = prove(out, name, group)
    except subprocess.CalledProcessError as error:
        # Isolate a rejected source proof. Propagate problems with the
        # toolchain, resource limits and replay instead of retrying them.
        if error.returncode != 1 or error.cmd[2:3] != ["check"]:
            raise
        report.setdefault("rejected", []).append(name)
        if len(group) > 1:
            middle = len(group) // 2
            a, b = group[:middle], group[middle:]
        else:
            label, info, jobs = group[0]
            if len(jobs) == 1:
                symbol = jobs[0][0]
                row, = [r for r in info["symbols"] if r["name"] == symbol]
                row.update(status="unproved", entry=f"{label}::Entry0", attempt=name,
                           reason="Heather did not accept this candidate")
                save(out, report)
                return
            middle = len(jobs) // 2
            a = [(label, info, jobs[:middle])]
            b = [(label, info, jobs[middle:])]
        print("Isolating candidates in", name, flush=True)
        certify(out, name + "_a", a, report)
        certify(out, name + "_b", b, report)
        return
    report["proofs"][name] = proof
    for label, info, jobs in group:
        rows = {r["name"]: r for r in info["symbols"]}
        for i, (symbol, _, _) in enumerate(jobs):
            row = rows[symbol]
            require(row["status"] == "unchecked", f"duplicate proof for {symbol}")
            row.update(status="frame checked", proof=name, entry=f"{label}::Entry{i}")
    save(out, report)


def run(paths, out, selected=None):
    out.mkdir(parents=True)
    report = {"files": [], "proofs": {}}
    pending = []
    for i, path in enumerate(files(paths)):
        label = f"File{i}"
        info, jobs = proposals(path, label, selected)
        report["files"].append(info)
        if "unavailable" in info:
            print(path, "unavailable", info["unavailable"], flush=True)
        if jobs:
            print(path, len(jobs), "candidates", flush=True)
            pending.append((label, info, jobs))
    save(out, report)
    require(report["files"], "no .o or .obj inputs")
    require(pending, "no candidates, see frames.json for the reasons")
    # Split large libraries at file boundaries. Credit only named
    # entries in a successful proof with a complete kernel replay.
    for i in range(0, len(pending), 12):
        certify(out, f"frames{i // 12}", pending[i:i + 12], report)
    print(report["counts"], "See", out / "frames.json", flush=True)
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("objects", type=Path, nargs="+", help="object files or directories containing .o or .obj files")
    cli.add_argument("--symbol", help="only consider this global text symbol")
    cli.add_argument("--controls", action="store_true", help="also test permissions, preserved registers and return values with GNU as")
    cli.add_argument("--out", required=True, type=Path, help="new output directory")
    args = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather root")
    try:
        report = run(args.objects, args.out, args.symbol)
        require(not report["counts"].get("unproved"), "some candidates were rejected, see frames.json")
        if args.controls:
            from frame_checks import controls
            controls(args.out / "controls")
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as e:
        print(e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
