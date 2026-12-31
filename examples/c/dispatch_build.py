"""Bind the Windows switch to a libuv archive and an unchanged client object."""

import json
from pathlib import Path

from dispatch_client import sites
from dispatch_coff import extract
from dispatch_image import measured
from dispatch_source import MAIN, WRITE, select
from k1 import HERE, require
from object_tables import single
from read import invoke, sha256

OBSERVER = HERE / "dispatch/observe.c"
NAMES = ("gcc", "clang")


def inventory(path, src):
    rows = json.loads(path.read_bytes())
    unit = single(u for u in rows if Path(u["source"]).resolve() == src)
    require(unit["profile"] == "mingw" and sha256(src.read_bytes()) == unit["source_sha256"],
            "expected an unchanged Windows error.c")
    starts = []
    for name in (MAIN, WRITE):
        item = single(f for f in unit["definitions"] if f["function"] == name)
        require(item["symbol"]["binding"] == "T", "not a global text symbol")
        starts.append(item["symbol"]["offset"])
    return unit, starts


def archive_member(library, obj):
    names = invoke(["ar", "t", str(library)]).decode().splitlines()
    require(names.count(obj.name) == 1, "expected one archive member for " + obj.name)
    data = invoke(["ar", "p", str(library), obj.name])
    require(data == obj.read_bytes(), "the named archive member differs from the audited object")
    return data


def collect(root, name, source, dest):
    folder = (root / name).resolve()
    path = folder / "extended/inventory.json"
    unit, starts = inventory(path, source)
    expanded = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(expanded) == unit["input_sha256"], "preprocessor output changed")
    location = dest / (name + ".i")
    location.write_bytes(expanded)
    archive = folder / "libuv.a"
    obj = archive_member(archive, Path(unit["object"]))
    require(sha256(obj) == unit["object_sha256"], "audited member changed")
    fields = ("object", "object_sha256", "source", "source_sha256", "input_sha256", "profile", "std", "preprocess")
    return dict(label=name.capitalize(), inventory=str(path), inventory_sha256=sha256(path.read_bytes()),
                archive=str(archive), archive_sha256=sha256(archive.read_bytes()), expansion=str(location),
                switch=select(expanded), starts=starts, **{k: unit[k] for k in fields})


def load(unit):
    path = Path(unit["inventory"])
    require(sha256(path.read_bytes()) == unit["inventory_sha256"], "changed Windows inventory")
    original, starts = inventory(path, Path(unit["source"]).resolve())
    require(starts == unit["starts"] and all(unit[k] == original[k] for k in
            ("object", "object_sha256", "source_sha256", "input_sha256", "profile", "std", "preprocess")),
            "different C build or text symbols")
    archive = Path(unit["archive"])
    require(sha256(archive.read_bytes()) == unit["archive_sha256"], "changed Windows library")
    obj = archive_member(archive, Path(unit["object"]))
    data = Path(unit["expansion"]).read_bytes()
    require(sha256(obj) == unit["object_sha256"] and sha256(data) == unit["input_sha256"],
            "changed Windows object or preprocessed bytes")
    require(canonical(select(data)) == canonical(unit["switch"]), "changed Windows switch selection")
    return data, obj


def canonical(record):
    return json.dumps(record, sort_keys=True)


def compile_client(build, out):
    client = out / (build.name + ".obj")
    command = [build.cc, *build.flags, "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror",
               "-I" + str(build.source / "include"), "-c", str(OBSERVER), "-o", str(client)]
    invoke(command)
    return dict(name=build.name, command=command, client=str(client), client_sha256=sha256(client.read_bytes()),
                source_sha256=sha256(OBSERVER.read_bytes()))


def observed(text, switch):
    inputs = [-(2**31), -(2**31) + 1, -4095, -1, 2**31 - 1, *range(11006)]
    values = [tuple(map(int, row.split())) for row in text.splitlines()]
    main = dict(switch["entries"])
    overrides = dict(switch["overrides"])
    require(len(values) == len(inputs), "incomplete Windows run")
    different = []
    for x, row in zip(inputs, values, strict=True):
        result = x if x <= 0 else main.get(x, switch["default"])
        writer = overrides.get(x, result)
        require(row == (x, result, writer), f"unexpected observation for {x}")
        if writer != result:
            different.append(row)
    return dict(inputs=len(inputs), calls=2*len(inputs), differences=different)


def observe(build, out, client, unit):
    name = build.name + "_calls_" + unit["label"].lower()
    exe = out / (name + ".exe")
    command = [build.cc, *build.flags, client["client"], unit["archive"],
               *build.link, *build.libraries, "-o", str(exe)]
    invoke(command)
    image = measured(exe)
    runner = [*build.runner, str(exe)]
    text = invoke(runner)
    log = out / (name + ".txt")
    log.write_bytes(text)
    results = observed(text, unit["switch"])
    link = extract(Path(unit["object"]).read_bytes(), image)
    require(list(link["placement"][2:4]) == unit["starts"], "symbol offsets changed")
    calls = sites(image)
    print(name, results["inputs"], "inputs,", len(calls), "sites,", link["rows"], "table words", flush=True)
    return dict(label=unit["label"], command=command, runner=runner, image=image, link=link, sites=calls,
                log=str(log), log_sha256=sha256(text), observed=results)
