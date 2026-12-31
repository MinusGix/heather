#!/usr/bin/env python3
"""Link every object from a trusted libuv audit. Check each ordinary text symbol in the resulting executable."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from k1 import HERE, ROOT, require
from libuv import Build
import lift
import lift_build
from read import sha256


def digest(path):
    return sha256(path.read_bytes())


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def inputs(libuv, inventory):
    root = libuv.resolve(strict=True)
    units = json.loads(inventory.read_bytes())
    require(units and (root / "include/uv.h").is_file(), "expected a libuv checkout and a nonempty build")
    profile, group = units[0]["profile"], units[0]["group"]
    require(profile in ("linux", "mingw") and group in ("1 clang", "1 gcc"), "expected one libuv audit")
    src = root / "src"
    platform = "win" if profile == "mingw" else "unix"
    result = {}
    for directory in (src, src / platform):
        for name, obj, unit in lift_build.selection(inventory, directory):
            require((unit["profile"], unit["group"]) == (profile, group), "mixed builds")
            file = (directory / name).relative_to(src).as_posix()
            result[file] = obj, unit
    require(len(result) == len(units) == len({v[0] for v in result.values()}), "unexpected or duplicate unit")
    return profile, group, sorted(result.items())


def link(args, profile, group, objects):
    """List the actual objects explicitly so even unreferenced functions enter this link."""
    out = args.out
    windows = profile == "mingw"
    clang = group == "1 clang"
    suffix = ".exe" if windows else ""
    image, mapping = out / ("whole" + suffix), out / "whole.map"
    client = HERE / "errname/client.c"
    trusted = dict(inventory=digest(args.inventory), client=digest(client), profile=profile, group=group,
                   objects=list(map(str, objects)))
    if args.no_relax:
        require(not windows, "--no-relax is for the ELF comparison")
        trusted["relax"] = False
    if not args.resume:
        if windows and clang:
            require(args.sysroot and args.sysroot.is_dir(), "Windows Clang needs --sysroot")
        cfg = SimpleNamespace(libuv=args.libuv, out=out, windows=windows, sysroot=args.sysroot)
        cc = Build(cfg, clang, link_only=True)
        cc.dest.mkdir(parents=True)
        obj = cc.dest / ("client" + cc.object)
        cc.run(cc.cc, *cc.flags, "-std=gnu11", "-O2", "-I", cc.source / "include", "-c", client, "-o", obj)
        options = ["-Wl,--no-relax"] if args.no_relax else []
        cc.run(cc.cc, *cc.flags, obj, *objects, *cc.link, *cc.libraries, *options,
               "-Wl,--discard-none", "-Xlinker", "-Map=" + str(mapping), "-o", image)
    record = dict(**trusted, image=digest(image), map=digest(mapping))
    path = out / "link.json"
    if args.resume:
        require(json.loads(path.read_bytes()) == record, "changed inventory, client, image or map")
    else:
        save(path, record)
    return image, mapping


def manifest(folder):
    return {p.name: digest(p) for p in sorted(folder.iterdir()) if p.name != "complete.json" and p.is_file()}


def certify(dest, file, obj, unit, image, mapping, keep):
    """Read back the object, link, proposals and actual replayed wires before retaining a compact copy."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        folder = Path(tmp) / "proofs"
        lift.inspect(SimpleNamespace(out=folder, object=obj, all=True, offset=0, length=None,
                                     linked=image, link_map=mapping, feature=[], controls=False))
        symbols = lift_build.verified(folder, obj, unit["object_sha256"], image, mapping)
        rows = [lift_build.record(unit, file, r) for r in symbols]
        receipt = json.loads((folder / "receipt.json").read_bytes())
        summary = dict(file=file, sha256=unit["object_sha256"], status=receipt["status"],
                       wires=keep, proofs=len(receipt["proofs"]), counts=receipt["counts"])
        final = Path(tmp) / "checked"
        final.mkdir()
        for path in folder.iterdir():
            if keep or path.suffix != ".k1":
                path.rename(final / path.name)
        save(final / "complete.json", dict(summary=summary, files=manifest(final)))
        final.rename(dest)
    return summary, rows


def trusted(folder, file, obj, unit, image_hash, map_hash):
    """Resume a trusted local run only. Do not count a read of the receipt as a new replay."""
    data = json.loads((folder / "complete.json").read_bytes())
    require(data["files"] == manifest(folder), f"changed saved files in {folder}")
    receipt = json.loads((folder / "receipt.json").read_bytes())
    require(receipt["file"] == str(obj) and receipt["sha256"] == unit["object_sha256"]
            and receipt["mapping"]["sha256"] == image_hash and receipt["mapping"]["map_sha256"] == map_hash,
            f"different object, executable or map in {folder}")
    rows = [lift_build.record(unit, file, r) for r in receipt["symbols"]]
    summary = data["summary"]
    require(summary["file"] == file and summary["sha256"] == unit["object_sha256"]
            and [r["symbol"] for r in rows] == lift.names(obj)
            and Counter(r["status"] for r in rows) == summary["counts"] == receipt["counts"]
            and summary["status"] == receipt["status"] and summary["proofs"] == len(receipt["proofs"]),
            f"different index in {folder}")
    return summary, rows


def retry(args, folder, file, obj, unit, image, mapping):
    """Finish the new attempt before moving the previous receipt out of the index."""
    attempt = Path(tempfile.mkdtemp(prefix="retry-", dir=args.out))
    fresh = attempt / "fresh"
    result = certify(fresh, file, obj, unit, image, mapping, args.keep_wires)
    old = attempt / "previous" / file
    old.parent.mkdir(parents=True)
    folder.rename(old)
    try:
        fresh.rename(folder)
    except OSError:
        old.rename(folder)
        raise
    print("  previous attempt", old, flush=True)
    return result


def run(args):
    profile, group, selected = inputs(args.libuv, args.inventory)
    image, mapping = link(args, profile, group, [obj for _, (obj, _) in selected])
    images = digest(image), digest(mapping)
    print(profile, group, len(selected), "objects", image, flush=True)
    if args.link_only:
        return
    all_rows, log = [], []
    for i, (file, (obj, unit)) in enumerate(selected, 1):
        folder = args.out / "objects" / file
        print(f"[{i}/{len(selected)}] {file}", flush=True)
        if folder.exists():
            require(args.resume, f"found an earlier proof in {folder}")
            info, rows = trusted(folder, file, obj, unit, *images)
            if args.retry_incomplete and info["status"] != "checked":
                print("  retrying", info["counts"], flush=True)
                info, rows = retry(args, folder, file, obj, unit, image, mapping)
            else:
                print("  reused trusted receipt", info["counts"], flush=True)
        elif not lift.names(obj):
            info = dict(file=file, sha256=unit["object_sha256"], status="no text names", counts={}, proofs=0)
            rows = []
        else:
            info, rows = certify(folder, file, obj, unit, image, mapping, args.keep_wires)
        all_rows.extend(rows)
        log.append(info)
    require((digest(image), digest(mapping)) == images, "link changed during inspection")
    require(inputs(args.libuv, args.inventory) == (profile, group, selected), "audit changed during inspection")
    counts = dict(Counter(r["status"] for r in all_rows))
    save(args.out / "objects.json", dict(counts=counts, units=log))
    with (args.out / "symbols.csv").open("w", newline="") as fp:
        lift_build.write(fp, all_rows)
    print(counts, "See", args.out / "symbols.csv", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv checkout used by libuv.py")
    cli.add_argument("inventory", type=Path, help="one build's audit/inventory.json")
    cli.add_argument("--out", type=Path, required=True, help="new directory under the checkout")
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot for linking with Windows Clang")
    cli.add_argument("--link-only", action="store_true", help="write an image and link map for individual lift.py runs")
    cli.add_argument("--no-relax", action="store_true", help="disable GNU ld relaxations in the ELF link")
    cli.add_argument("--keep-wires", action="store_true", help="keep the large .k1 files after checking and replay")
    cli.add_argument("--resume", action="store_true", help="use this trusted link and earlier completed receipts")
    cli.add_argument("--retry-incomplete", action="store_true",
                     help="with --resume, recheck units with missing verdicts and retain the previous attempts")
    args = cli.parse_args()
    if args.retry_incomplete and (not args.resume or args.link_only):
        cli.error("--retry-incomplete requires --resume without --link-only")
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() != args.resume:
        cli.error("run at the checkout root with a new output directory, or --resume a trusted earlier run")
    try:
        run(args)
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
