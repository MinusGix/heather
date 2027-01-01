#!/usr/bin/env python3
"""Exercise three queue moves using the same helpers as libuv's linked work callback."""

import argparse
from pathlib import Path
import subprocess
from types import SimpleNamespace

from accessors import observations
from k1 import ROOT, require
from libuv import Build
from lift_libuv import digest, save
import owner_clients
from queue_evidence import CLIENT, CLIENTS, EXPECTED, KEYS, PROBE, collect, layout, pool_files, sources, spans
from read import invoke, sha256


def one(args, group):
    build, data = group["build"], group["data"]
    target = build["platform"]
    unit = build["units"]["pool"]
    cfg = SimpleNamespace(out=args.out / target, libuv=args.libuv, windows=target == "windows", sysroot=args.sysroot)
    cc = Build(cfg, build["compiler"] == "clang")
    require(Path(cc.cc).resolve() == Path(unit["preprocess"][0]).resolve()
            and (cc.source / "src/threadpool.c").resolve() == Path(unit["source"]).resolve(),
            "use the compiler and libuv tree of the original callback experiment")
    cc.dest.mkdir(parents=True)
    expanded = cc.dest / "client.i"
    obj = cc.dest / ("client" + cc.object)
    exe = cc.path("move")
    link = cc.dest / "client.map"
    flags = [cc.cc, *cc.flags, "-std=gnu11", "-O3", "-fno-strict-aliasing"]
    cc.run(*flags, "-I", cc.source / "include", "-I", cc.source / "src", "-E", CLIENT, "-o", expanded)
    source = expanded.read_bytes()
    client = spans(source, pool=False)
    sources(data, group["selected"], source, client)
    # Check offsets on the actual threadpool expansion, including its target flags.
    measured = observations(cc.dest, dict(unit, build=dict(directory=str(ROOT))), data, PROBE, len(KEYS))
    offsets = layout(cc.dest, data, dict(probe=measured), build["layout"])
    cc.run(*flags, "-Wall", "-Wextra", "-Werror", "-x", "cpp-output", "-c", expanded, "-o", obj)
    cc.run(cc.cc, *cc.flags, obj, *cc.link, "-Wl,--discard-none", "-Xlinker", "-Map=" + str(link), "-o", exe)
    functions = {n: owner_clients.load(obj, n, exe, link) for n in CLIENTS}
    response = invoke([*cc.runner, exe]).decode("ascii").strip()
    require(response == EXPECTED, f"unexpected response {response}")
    print(target, cc.name, offsets, response, flush=True)
    return dict(input=unit["input_sha256"], expanded=sha256(source), probe=measured, layout=offsets,
                client=client, pool=group["selected"], edit=group["changed"], commands=cc.commands,
                object=str(obj), object_sha256=digest(obj), image=str(exe), image_sha256=digest(exe),
                map=str(link), map_sha256=digest(link), functions=functions, observed=response)


def run(args):
    stamp, pool, _ = pool_files(args.clients)
    if any(k.startswith("windows_") for k in pool):
        require(args.sysroot is not None, "supply --sysroot for Windows builds")
    args.out.mkdir()
    path = args.out / "observed.json"
    report = dict(client=digest(CLIENT), callback=stamp, status="running", builds={})
    for key, job in pool.items():
        report["builds"][key] = one(args, job)
        save(path, report)
    report["status"] = "observed"
    save(path, report)
    collect(args.out, args.clients)
    print("Rechecked", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted source tree used by owner_clients.py")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py output")
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot for Windows Clang")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run from the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
