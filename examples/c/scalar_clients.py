#!/usr/bin/env python3
"""Link and exercise the libuv or scalar/edge.c experiment with both callers."""

import argparse
from pathlib import Path
import subprocess

from flag_clients import digest
from k1 import HERE, ROOT, require
from libuv import Build
from read import invoke, sha256
from scalar_link import check_links, load, observe


def provider(unit, libuv):
    obj = Path(unit["object"])
    if not libuv:
        return obj
    path = Path(unit["build"]["directory"]) / "libuv.a"
    require(invoke(["ar", "t", path]).splitlines().count(obj.name.encode()) == 1
            and sha256(invoke(["ar", "p", path, obj.name])) == unit["object_sha256"],
            "not the original archive member")
    return path


def run_one(opt, tool, unit):
    libuv = bool(opt.libuv)
    wrapped = unit["mode"] == "wrap"
    src = HERE / "scalar" / ("observe.c" if libuv else "boundaries.c")
    flags = ["-I" + str(tool.source / "include")] if libuv else ["-DWRAPPED_PROVIDER"] if wrapped else []
    tag = tool.name + "_" + unit["entry"]
    obj = opt.out / (tag + tool.object)
    exe = opt.out / (tag + tool.suffix)
    args = [tool.cc, *tool.flags]
    cc = [*args, "-std=gnu11", "-O1", "-fno-unroll-loops", "-Wall", "-Wextra", "-Werror",
          *flags, "-c", str(src), "-o", str(obj)]
    invoke(cc)
    material = provider(unit, libuv)
    before = list(map(digest, (src, obj, material)))
    link = [*args, str(obj), str(material), *tool.link, *(tool.libraries if libuv else []), "-o", str(exe)]
    invoke(link)
    require(list(map(digest, (src, obj, material))) == before, "changed scalar link inputs")
    image = observe(unit, exe)
    run = [*tool.runner, str(exe)]
    output = invoke(run).decode().strip()
    if libuv:
        calls, expected = 65550, "65544 translations and 6 size and descriptor calls"
    else:
        skipped = int(not wrapped)
        calls = 4 * 65543 - skipped
        expected = f"{calls} calls, {skipped} skipped"
    require(digest(exe) == image["sha256"] and output == expected, f"unexpected run of {exe}")
    print(tag, len(image["sites"]), "sites,", output, flush=True)
    return dict(**image, client=tool.name, source_sha256=before[0], client_sha256=before[1],
                provider_sha256=before[2], compile=cc, link=link, run=run, calls=calls, output=output)


def clients(opt):
    folder = opt.folder.resolve()
    units, source = load(folder)
    opt.out = opt.out.resolve()
    opt.out.mkdir(parents=True)
    rows = []
    for unit in units.values():
        windows = unit["abi"] == "windows"
        require(not windows or (not opt.libuv and opt.sysroot), "need --sysroot for the MinGW callers")
        for clang in (False, True):
            args = argparse.Namespace(libuv=opt.libuv or HERE, windows=windows, out=opt.out, sysroot=opt.sysroot)
            rows.append(run_one(opt, Build(args, clang), unit))
    print(len(rows), "links,", sum(r["calls"] for r in rows), "calls", flush=True)
    check_links(folder, rows, opt.out, source)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="output of scalar.py")
    cli.add_argument("--libuv", type=Path, help="use the Linux libuv builds instead of scalar/edge.c")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows callers")
    cli.add_argument("--out", required=True, type=Path)
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run in the Heather checkout")
        clients(opt)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
