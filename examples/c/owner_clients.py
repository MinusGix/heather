#!/usr/bin/env python3
"""Build and run libuv's queue callback before and after substituting handle->loop."""

import argparse
import json
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import HERE, ROOT, require
from libuv import Build
import lift_input
from lift_libuv import digest, inputs, save
from linked_image import Image
from owner_inputs import collect
from read import invoke
from relocate import Mapping


CLIENT = HERE / "owner/client.c"
FUNCTIONS = dict(loop="uv_loop_init", async_init="uv_async_init", pool="uv__work_done")


def probe(cc, observer):
    options = ["-DWATCH_LOCK"] if observer else []
    obj = cc.dest / (("watch" if observer else "client") + cc.object)
    cc.run(cc.cc, *cc.flags, "-std=gnu11", "-O2", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
           *options, "-I", cc.source / "include", "-c", CLIENT, "-o", obj)
    return obj


def load(obj, name, image, mapping):
    data = obj.read_bytes()
    m = Mapping(obj, data, image, mapping)
    row, observed = lift_input.read(obj, name, image=image, mapping=m)
    require(observed == data and row["skip"] == 0, f"different inputs for {name}")
    return row


def inspect(dest, host, provider, version, image, mapping, target):
    """Keep the registration, initialization and callback in the same uninstrumented link."""
    units = host["units"]
    pool = provider["units"]["pool"]
    selected = dict(loop=units["loop"], async_init=units["async"],
                    pool=pool if version == "original" else pool["edit"])
    exe = Image(image, target)
    rows = {}
    for key, name in FUNCTIONS.items():
        entry = selected[key]
        row = load(Path(entry["object"]), name, image, mapping)
        require(row["object_sha256"] == entry["object_sha256"] and
                row["linked"]["address"] == exe.address(name), f"unexpected {name}")
        rows[key] = row
    report = dest / (image.name + ".json")
    save(report, rows)
    return dict(path=str(report), sha256=digest(report), mutex=exe.address("uv_mutex_lock"),
                routines={r["name"]: dict(entry=r["linked"]["address"], length=r["length"],
                                          fields=len(r["relocation"]["fields"]),
                                          instructions=len(r["lines"])) for r in rows.values()})


def link(cc, host, provider, objects, version, client, watch):
    edited = version == "changed"
    pool = provider["units"]["pool"]
    obj = Path((pool["edit"] if edited else pool)["object"])
    items = [obj if name == "threadpool.c" else o for name, (o, _) in objects.items()]
    name = provider["compiler"] + "-" + version
    image = cc.path(name)
    mapping = cc.dest / (name + ".map")
    cc.run(cc.cc, *cc.flags, client, *items, *cc.link, *cc.libraries, "-Wl,--discard-none",
           "-Xlinker", "-Map=" + str(mapping), "-o", image)
    target = "windows" if cc.suffix else "linux"
    evidence = inspect(cc.dest, host, provider, version, image, mapping, target)
    identity = digest(image), digest(mapping)
    jobs = invoke([*cc.runner, image]).splitlines()
    require(jobs == [b"512"], f"unexpected jobs {jobs}")
    require(identity == (digest(image), digest(mapping)), "client image changed")

    # A different executable, single-threaded with no work pending. The
    # wrapper observes the actual argument, then calls the real mutex lock.
    trace = cc.path(name + "-watch")
    cc.run(cc.cc, *cc.flags, watch, *items, *cc.link, *cc.libraries, "-Wl,--wrap=uv_mutex_lock", "-o", trace)
    before = digest(trace)
    choices = invoke([*cc.runner, trace]).splitlines()
    require(before == digest(trace) and choices == ([b"0101"] if edited else [b"0011"]),
            f"unexpected lock observation {choices}")
    locks = choices[0].decode()
    print(target, cc.name, provider["compiler"], version, "completed 512 jobs, locks", locks, flush=True)
    return dict(platform=target, host=cc.name, pool=provider["compiler"], version=version, jobs=512,
                image=str(image), image_sha256=identity[0], map=str(mapping), map_sha256=identity[1],
                watch_sha256=before, locks=locks, evidence=evidence)


def platform(args, build, windows, report):
    target = "windows" if windows else "linux"
    cfg = SimpleNamespace(libuv=args.libuv, out=args.out / target, windows=windows, sysroot=args.sysroot)
    datasets = []
    for clang in (False, True):
        cc = Build(cfg, clang)
        inv = build / cc.name / "audit/inventory.json"
        rec, slices, objects = collect(cc, inv)
        if datasets:
            require(datasets[0][1]["layout"] == rec["layout"], "incompatible layouts for a mixed link")
        datasets.append((cc, rec, inv, objects))
        src = cc.dest / "slices.json"
        save(src, {k: v.decode("ascii") for k, v in slices.items()})
        rec.update(platform=target, slices=str(src), slices_sha256=digest(src))
        report["builds"].append(rec)
        print(target, cc.name, rec["layout"], flush=True)

    for cc, host, _, objects in datasets:
        client = probe(cc, False)
        watch = probe(cc, True)
        for _, provider, _, _ in datasets:
            for version in ("original", "changed"):
                report["links"].append(link(cc, host, provider, objects, version, client, watch))
                save(args.out / "receipt.json", report)
    for cc, rec, inv, objects in datasets:
        require(digest(inv) == rec["inventory_sha256"] and dict(inputs(cc.source, inv)[2]) == objects,
                "changed libuv audit or object")


def run(args):
    args.out.mkdir(parents=True)
    report = dict(status="collecting", client_sha256=digest(CLIENT), builds=[], links=[])
    for build, windows in [(args.linux, False), (args.windows, True)]:
        if build:
            platform(args, build, windows, report)
    require(report["client_sha256"] == digest(CLIENT), "changed client")
    report.update(status="observed", jobs=sum(item["jobs"] for item in report["links"]))
    save(args.out / "receipt.json", report)
    print(len(report["links"]), "queue clients and as many lock observers,", report["jobs"], "jobs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libuv", type=Path, help="trusted checkout used to build libuv")
    parser.add_argument("--linux", type=Path, help="Linux libuv.py output")
    parser.add_argument("--windows", type=Path, help="Windows libuv.py output")
    parser.add_argument("--sysroot", type=Path, help="MinGW sysroot for Windows Clang")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out = args.out.resolve()
    if not (args.linux or args.windows) or args.windows and not args.sysroot:
        parser.error("select at least one build and supply --sysroot for Windows")
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        parser.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
