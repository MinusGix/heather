#!/usr/bin/env python3
"""Run a deterministic cancellation and completion study on the original libuv objects."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import HERE, ROOT, require
from libuv import Build
from lift_libuv import digest, inputs, save
from owner_clients import load
from owner_evidence import collect


CLIENT = HERE / "queue/completions.c"


def readback(cc, image, error):
    """Compare all three observed returns to a modulo-2^64 prediction in Python."""
    run = subprocess.run([*cc.runner, image, "--metrics"], capture_output=True, text=True,
                         timeout=120, env=dict(os.environ, UV_THREADPOOL_SIZE="1"))
    lines = run.stdout.splitlines()
    require(run.returncode == 0 and len(lines) == 257
            and lines[-1] == f"batches 256 normal 768 cancelled 1024 status {error}",
            f"unexpected measurement trace {run.returncode} {lines[-1:]} {run.stderr}")
    examples = []
    for i, line in enumerate(lines[:-1]):
        wrap, zero, mask = i // 128, (i // 64) % 2, i % 64
        initial = (2**64 - 3, 2**64 - 2) if wrap else (41, 9)
        events = (initial[0] + 5) % 2**64
        waiting = (initial[1] + (5 if zero else 0)) % 2**64
        expected = [mask, wrap, zero, events, waiting, events, waiting, 0, 0]
        require([int(x) for x in line.split()] == expected, f"{image} got {line}, expected {expected}")
        if not mask:
            examples.append(dict(start=initial, timeout=0 if zero else -1, six=[events, waiting],
                                 one=[events, waiting], empty=[0, 0]))
    path = image.with_suffix(".metrics")
    path.write_text(run.stdout)
    return dict(batches=len(lines) - 1, returns=3 * (len(lines) - 1), sha256=digest(path), examples=examples)


def trial(cc, objects, unit, name, platform, observe):
    """Relink the observed host objects and the selected threadpool with a new main."""
    pool = Path(unit["object"])
    caller = cc.dest / ("jobs" + cc.object)
    items = [pool if k == "threadpool.c" else entry[0] for k, entry in objects.items()]
    image, mapping = cc.path(name), cc.dest / (name + ".map")
    cc.run(cc.cc, *cc.flags, caller, *items, *cc.link, *cc.libraries, "-Wl,--discard-none",
           "-Xlinker", "-Map=" + str(mapping), "-o", image)
    row = load(pool, "uv__work_done", image, mapping)
    require(row["object_sha256"] == unit["object_sha256"], "changed callback object")
    sites = {}
    for symbol in ("uv_queue_work", "uv__queue_done"):
        extra = load(pool, symbol, image, mapping)
        require(extra["object_sha256"] == row["object_sha256"]
                and extra["linked"]["sha256"] == row["linked"]["sha256"]
                and extra["linked"]["map_sha256"] == row["linked"]["map_sha256"], "different request image")
        sites[symbol] = dict(body=extra["bytes_sha256"], address=extra["linked"]["address"])
    result = observe(cc, image, mapping, platform, caller)
    require(digest(image) == row["linked"]["sha256"] and digest(mapping) == row["linked"]["map_sha256"],
            "changed completion image")
    return dict(result, image=digest(image), mapping=digest(mapping), pool=digest(pool),
                callback=row["bytes_sha256"], address=row["linked"]["address"], sites=sites)


def measure(cc, image, mapping, platform, caller):
    # Set this before process creation, including the Windows C runtime.
    response = subprocess.run([*cc.runner, image], capture_output=True, text=True,
                              timeout=90, env=dict(os.environ, UV_THREADPOOL_SIZE="1"))
    observed = response.stdout.strip()
    error = -125 if platform == "linux" else -4081
    require(response.returncode == 0 and observed == f"batches 64 normal 192 cancelled 256 status {error}",
            f"unexpected completion trace {response.returncode} {observed} {response.stderr}")
    measurements = readback(cc, image, error)
    print(platform, cc.name, image.stem, observed, "direct returns", measurements["returns"], flush=True)
    return dict(observed=observed, measurements=measurements)


def compile_jobs(cc, flags, source, caller):
    cc.run(*flags, "-c", source, "-o", caller)
    return {}


def run(args, *, source=CLIENT, compile_client=compile_jobs, observe=measure):
    stamp, _ = collect(args.clients)
    owner = json.loads((args.clients / "receipt.json").read_bytes())
    builds = {(b["platform"], b["compiler"]): b for b in owner["builds"]}
    report = dict(status="running", clients=stamp, source=digest(source), hosts={})
    args.out.mkdir()
    for (target, compiler), host in builds.items():
        windows = target == "windows"
        cfg = SimpleNamespace(out=args.out / target, libuv=args.libuv, windows=windows, sysroot=args.sysroot)
        if windows:
            require(args.windows and args.sysroot, "supply Windows inventories and sysroot")
        cc = Build(cfg, compiler == "clang")
        inventory = (args.windows if windows else args.linux) / compiler / "audit/inventory.json"
        require(digest(inventory) == host["inventory_sha256"], "different inventory")
        objects = dict(inputs(cc.source, inventory)[2])
        require(objects["threadpool.c"][0].resolve() == Path(host["units"]["pool"]["object"]).resolve(),
                "different callback build")
        cc.dest.mkdir(parents=True)
        caller = cc.dest / ("jobs" + cc.object)
        flags = [cc.cc, *cc.flags, "-std=gnu11", "-O2", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
                 "-I", cc.source / "include", "-I", cc.source / "src"]
        details = compile_client(cc, flags, source, caller)
        group = dict(caller=digest(caller), links={}, commands=cc.commands, **details)
        report["hosts"][target + "_" + compiler] = group
        for other in ("gcc", "clang"):
            pool = builds[target, other]["units"]["pool"]
            for version, unit in [("original", pool), ("changed", pool["edit"])]:
                name = other + "-" + version
                group["links"][name] = trial(cc, objects, unit, name, target, observe)
                save(args.out / "observed.json", report)
        require(digest(inventory) == host["inventory_sha256"] and dict(inputs(cc.source, inventory)[2]) == objects
                and digest(caller) == group["caller"], "changed host inputs")
    require(digest(source) == report["source"] and collect(args.clients)[0] == stamp, "changed inputs")
    report["status"] = "observed"
    save(args.out / "observed.json", report)


def main(description=__doc__, study=run):
    cli = argparse.ArgumentParser(description=description)
    cli.add_argument("libuv", type=Path, help="trusted libuv tree used by owner_clients.py")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("linux", type=Path, help="directory with gcc and clang audits")
    cli.add_argument("--windows", type=Path, help="same for Windows")
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run from the checkout root with a new output directory")
    try:
        study(args)
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
