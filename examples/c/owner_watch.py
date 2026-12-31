#!/usr/bin/env python3
"""Observe the fresh, already open and EMFILE paths in separate single-threaded Linux links."""

import argparse
import json
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import HERE, ROOT, require
from libuv import Build
from lift_libuv import digest, inputs, save
from owner_evidence import collect
from read import invoke


CLIENT = HERE / "owner/watch.c"


def run(args):
    args.out.mkdir(parents=True)
    receipt, pairs = collect(args.experiment)
    observed = json.loads((args.experiment / "receipt.json").read_bytes())
    builds = {b["compiler"]: b for b in observed["builds"] if b["platform"] == "linux"}
    require(set(builds) == {"gcc", "clang"}, "missing Linux owner experiment")
    config = SimpleNamespace(libuv=args.libuv, out=args.out, windows=False, sysroot=None)
    result = dict(experiment=receipt, source=digest(CLIENT), observations=[])
    for clang in (False, True):
        cc = Build(config, clang)
        cc.dest.mkdir()
        inv = args.linux / cc.name / "audit/inventory.json"
        require(digest(inv) == builds[cc.name]["inventory_sha256"], "changed Linux inventory")
        profile, group, units = inputs(cc.source, inv)
        require((profile, group) == ("linux", "1 " + cc.name), "wrong inventory")
        observer = cc.dest / "watch.o"
        cc.run(cc.cc, *cc.flags, "-std=gnu11", "-O2", "-D_GNU_SOURCE", "-Wall", "-Wextra", "-Werror",
               "-I", cc.source / "include", "-I", cc.source / "src", "-c", CLIENT, "-o", observer)
        for p in pairs:
            if not p["name"].startswith("Linux" + cc.name.title()):
                continue
            for version, program in p["programs"].items():
                pool = program["pool"]
                callback = Path(pool["file"])
                require(digest(callback) == pool["object_sha256"], "changed callback")
                files = [callback if name == "threadpool.c" else obj for name, (obj, _) in units]
                path = cc.dest / (p["name"] + "-" + version)
                cc.run(cc.cc, *cc.flags, observer, *files, *cc.link, *cc.libraries,
                       "-Wl,--wrap=uv_async_init,--wrap=eventfd,--wrap=uv__io_init_start", "-o", path)
                identity = digest(path)
                success = invoke([path]).decode("ascii").splitlines()
                failure = invoke([path, "exhaust"]).decode("ascii").splitlines()
                require(success == ["closed eventfd io open"] and failure == ["closed eventfd EMFILE"]
                        and digest(path) == identity, "incomplete watcher trace")
                result["observations"].append(dict(pair=p["name"], version=version,
                                                   image=identity, success=success, failure=failure))
                print(p["name"], version, *success, *failure)
        require(inputs(cc.source, inv)[2] == units and digest(inv) == builds[cc.name]["inventory_sha256"],
                "changed inputs")
    require(len(result["observations"]) == 8 and receipt == collect(args.experiment)[0]
            and result["source"] == digest(CLIENT), "inputs changed or missing link")
    save(args.out / "watch.json", result)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv source")
    cli.add_argument("linux", type=Path, help="Linux libuv.py output")
    cli.add_argument("experiment", type=Path, help="owner_clients.py output on this checkout")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.experiment = args.experiment.resolve()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
