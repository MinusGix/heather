#!/usr/bin/env python3
"""Use unchanged C callers to test the length precondition on a scalar replacement."""

import argparse
import json
from pathlib import Path
import subprocess

from check import targets
from flag_clients import digest
from forward_proof import controls, prove
from k1 import HERE, ROOT, require
from libuv import Build
from linked_image import Image, listing
from read import invoke, sha256
from scalar_link import check_links, load, observe

CALLERS = ("bounded", "one_extra")


def client(opt, name, abi, cc, flags):
    tag = f"{name}_{abi}"
    args = argparse.Namespace(libuv=HERE, windows=abi == "windows", out=opt.out, sysroot=opt.sysroot)
    tool = Build(args, name == "clang")
    src = HERE / "scalar" / "bounded.c"
    main = HERE / "scalar" / "observe_range.c"
    caller = opt.out / (tag + ".o")
    program = opt.out / (tag + "_main.o")
    unit = opt.out / (tag + ".i")
    prefix = [cc, *flags, "-std=c17", "-O2"]
    preprocess = [*prefix, "-E", str(src)]
    compile_caller = [*prefix, "-c", str(src), "-o", str(caller)]
    compile_main = [tool.cc, *tool.flags, "-std=c17", "-O2", "-c", str(main), "-o", str(program)]
    sources = [digest(src), digest(main)]
    unit.write_bytes(invoke(preprocess))
    invoke(compile_caller)
    invoke(compile_main)
    require(sources == [digest(src), digest(main)], "changed C caller")
    record = dict(client=tag, abi=abi, compiler=invoke([cc, "--version"]).decode().splitlines()[0],
                  source_sha256=sources[0], main_sha256=sources[1], preprocess=preprocess,
                  compile_caller=compile_caller, compile_main=compile_main, expansion=str(unit),
                  input_sha256=digest(unit), caller_sha256=digest(caller), program_sha256=digest(program))
    return tool, record, caller, program


def link(out, tool, build, caller, program, provider):
    obj = Path(provider["object"])
    exe = out / (build["client"] + "_" + provider["entry"] + tool.suffix)
    link_args = [tool.cc, *tool.flags, str(program), str(caller), str(obj), *tool.link, "-o", str(exe)]
    invoke(link_args)
    require([digest(f) for f in (caller, program, obj)] ==
            [build["caller_sha256"], build["program_sha256"], provider["object_sha256"]], "changed object")
    runner = [*tool.runner, str(exe)]
    output = invoke(runner).decode().strip()
    changes = 0 if provider["group"] == "original" else 4
    require(output == f"176 calls, {changes} changes", f"unexpected output of {exe}: {output}")
    print(exe.name, output, flush=True)
    image = Image(exe, "linux" if provider["abi"] == "sysv" else "windows")
    sites = []
    for name in CALLERS:
        row = observe(provider, exe, name, jumps=True)
        site, = row["sites"]
        require(row["sha256"] == image.identity()["sha256"] and not site["instruction"].startswith("e8"),
                f"expected a tail jump from {name}")
        pc = image.address(name)
        require(pc < site["pc"], "expected code to prepare arguments")
        off, block = image.block(pc, site["pc"] - pc, b"CODE")
        lines = listing(exe, pc, block)
        sites.append(dict(site, caller=name, entry=pc, entry_offset=off, lines=lines, prefix=block.hex()))
    return dict(**image.identity(), unit=provider["entry"], client=build["client"], link=link_args, run=runner,
                output=output, calls=176, changes=changes, sites=sites)


def build(opt):
    units, source = load(opt.folder)
    windows = any(u["abi"] == "windows" for u in units.values())
    require(not windows or opt.sysroot, "pass --sysroot for Windows callers")
    opt.out.mkdir(parents=True)
    clients, links = [], []
    for spec in targets(windows):
        tool, row, caller, program = client(opt, *spec)
        clients.append(row)
        for unit in units.values():
            if unit["abi"] != row["abi"]:
                continue
            require([f["id"] for f in unit["functions"]] == ["in_range"], "select in_range only")
            links.append(link(opt.out, tool, row, caller, program, unit))
    report = dict(receipt_sha256=source, clients=clients, links=links)
    (opt.out / "clients.json").write_text(json.dumps(report, indent=2) + "\n")
    print(len(links), "links,", sum(r["calls"] for r in links), "calls,", sum(r["changes"] for r in links),
          "changes from one_extra", flush=True)
    check_links(opt.folder, links, opt.out, source, pair=True)
    prove(opt.folder, opt.out, opt.out / "complete")
    if opt.controls:
        controls(opt.out, opt.out / "controls")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="scalar.py output for index.c and shorter.c")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows clients")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true", help="also check changes to the caller and its prefix")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run from the Heather root")
        opt.out = opt.out.resolve()
        build(opt)
    except (OSError, TypeError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
