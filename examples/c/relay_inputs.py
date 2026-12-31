#!/usr/bin/env python3
"""Measure actual lock calls and select one-pointer wrappers in the same executables."""

import argparse
import json
from pathlib import Path
import re
import resource
import signal
import subprocess
from types import SimpleNamespace

from due_select import compile_expanded
from k1 import HERE, ROOT, require
from libuv import Build
from lift_input import read
from lift_libuv import digest, inputs, save
from read import invoke, sha256
from relocate import Mapping

CLIENT = HERE / "owner/mutex.c"
PATTERN = re.compile(rb"^void (\w+)\((\w+)\* (\w+)\) \{\s+"
                     rb"(?:if \((\w+)\(\3\)\)\s+abort\(\);|(\w+)\(\3\);)\s+\}", re.M)


def select(data):
    result = {}
    for m in PATTERN.finditer(data):
        name, tag, arg, checked, plain = (s.decode("ascii") if s else None for s in m.groups())
        require(name not in result, f"duplicate definition of {name}")
        result[name] = dict(tag=tag, arg=arg, call=checked or plain, guard=bool(checked),
                            span=list(m.span()), sha256=sha256(m[0]))
    require("uv_mutex_lock" in result, "no lock")
    return result


def asserts(functions):
    """Ask the build compiler about typedefs and provider signatures."""
    parts = ['_Static_assert(sizeof(void*) == 8 && sizeof(int) == 4, "x64");']
    for name, f in functions.items():
        for symbol, ret in [(name, "void"), (f["call"], "int" if f["guard"] else "void")]:
            parts.append(f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{symbol}), '
                         f'{ret} (*)({f["tag"]} *)), "{symbol}");')
    return ("\n" + "\n".join(parts) + "\n").encode()


def expanded(dest, unit):
    data = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    obj = Path(unit["object"])
    require(sha256(data) == unit["input_sha256"] and digest(Path(unit["source"])) == unit["source_sha256"],
            "different thread.c")
    functions = select(data)
    typed = dest / "typed.i"
    typed.write_bytes(data + asserts(functions))
    rebuilt, command = compile_expanded(unit, typed)
    # Check the cold partition too. The assertions do not generate code.
    sections = {}
    for label in (".text", ".text.unlikely"):
        outputs = []
        for i, candidate in enumerate((obj, rebuilt)):
            path = dest / f"code{i}{label}"
            invoke(["objcopy", "-O", "binary", "--only-section=" + label, candidate, path])
            outputs.append(path.read_bytes())
        require(outputs[0] == outputs[1] and (label != ".text" or outputs[0]), f"different {label}")
        sections[label] = dict(bytes=len(outputs[0]), sha256=sha256(outputs[0]))
    return dict(path=str(typed), sha256=digest(typed), input=sha256(data), size=len(data),
                object=str(obj), object_sha256=digest(obj), command=command, rebuilt=digest(rebuilt),
                sections=sections, functions=functions)


def programs(obj, image, linkmap, names):
    data = obj.read_bytes()
    mapping = Mapping(obj, data, image, linkmap)
    records = {}
    for name in names:
        parts = [name]
        if any(s["name"] == name + ".cold" and s["function"] for s in mapping.symbols.values()):
            parts.append(name + ".cold")
        rows = []
        for symbol in parts:
            row, original = read(obj, symbol, image=image, mapping=mapping)
            require(data == original and row["skip"] == 0 and not row["features"], symbol)
            rows.append(row)
        require(rows[0]["linked"]["address"] == mapping.image.address(name), name)
        records[name] = rows
    return records


def execute(cc, image, *, edited=False):
    win = bool(cc.suffix)
    got = subprocess.run([*cc.runner, image], stdout=subprocess.PIPE, check=True, timeout=120)
    ordinary = got.stdout.decode("ascii").splitlines()
    require(ordinary == ["acquired twice" if win else "busy", "recursive returned twice"], ordinary)
    if win:
        return dict(ordinary=ordinary)
    # The checked run deliberately exercises the real library's abort path
    # in a child process. No fault injection or replacement pthread routine.
    child = subprocess.run([image, "checked"], stdout=subprocess.PIPE, timeout=10)
    if edited:
        trace = child.stdout.decode("ascii").splitlines()
        require(child.returncode == 0 and trace == ["pthread EDEADLK", "returned after error"],
                (child.returncode, child.stdout))
        return dict(ordinary=ordinary, errorcheck=trace)
    require(child.returncode == -signal.SIGABRT and child.stdout == b"pthread EDEADLK\n",
            (child.returncode, child.stdout))
    return dict(ordinary=ordinary, errorcheck=["pthread EDEADLK", "SIGABRT"])


def remove_guard(original):
    function = select(original)["uv_mutex_lock"]
    start, end = function["span"]
    body = original[start:end]
    guard = b"if (pthread_mutex_lock(mutex))\n    abort();"
    require(body.count(guard) == 1, "unexpected guard")
    # Keep subsequent line numbers and the actual provider unchanged.
    result = body.replace(guard, b"pthread_mutex_lock(mutex);\n")
    return original[:start] + result + original[end:]


def replace(cc, client, units, source):
    original = Path(source["path"]).read_bytes()[:source["size"]]
    data = remove_guard(original)
    path = cc.dest / "ignore.i"
    path.write_bytes(data)
    obj, command = compile_expanded(dict(units)["unix/thread.c"][1], path)
    files = [obj if key == "unix/thread.c" else o for key, (o, _) in units]
    image, linkmap = cc.path("ignore"), cc.dest / "ignore.map"
    cc.run(cc.cc, *cc.flags, client, *files, *cc.link, *cc.libraries,
           "-Wl,--discard-none", "-Xlinker", "-Map=" + str(linkmap), "-o", image)
    observations = execute(cc, image, edited=True)
    rows = programs(obj, image, linkmap, ["uv_mutex_lock"])
    print(cc.name, "ignored lock result", observations, flush=True)
    return dict(path=str(path), input=sha256(data), object=str(obj), object_sha256=digest(obj),
                command=command, function=select(data)["uv_mutex_lock"], rows=rows, observations=observations,
                image=str(image), map=str(linkmap), image_sha256=digest(image), map_sha256=digest(linkmap))


def one(cc, inventory):
    cc.dest.mkdir(parents=True)
    fingerprint = digest(inventory)
    profile, group, units = inputs(cc.source, inventory)
    win = bool(cc.suffix)
    require(profile == ("mingw" if win else "linux") and group == "1 " + cc.name, "different build")
    obj, unit = dict(units)["win/thread.c" if win else "unix/thread.c"]
    source = expanded(cc.dest, unit)
    require(obj == Path(source["object"]), "different thread object")
    client = cc.dest / ("app" + cc.object)
    cc.run(cc.cc, *cc.flags, "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror",
           "-I", cc.source / "include", "-c", CLIENT, "-o", client)
    path, linkmap = cc.path("mutex"), cc.dest / "mutex.map"
    cc.run(cc.cc, *cc.flags, client, *(o for _, (o, _) in units), *cc.link, *cc.libraries,
           "-Wl,--discard-none", "-Xlinker", "-Map=" + str(linkmap), "-o", path)
    before = digest(path), digest(linkmap)
    rows = programs(obj, path, linkmap, source["functions"])
    observed = execute(cc, path)
    edit = None if win else replace(cc, client, units, source)
    require(before == (digest(path), digest(linkmap)) and digest(inventory) == fingerprint
            and inputs(cc.source, inventory)[2] == units, "changed link inputs")
    print(profile, cc.name, len(rows), observed, flush=True)
    return dict(source=source, rows=rows, observations=observed, edit=edit, inventory=fingerprint,
                image=str(path), map=str(linkmap), image_sha256=before[0], map_sha256=before[1])


def verify_link(run, obj, names):
    image, linkmap = Path(run["image"]), Path(run["map"])
    require(digest(image) == run["image_sha256"] and digest(linkmap) == run["map_sha256"], "changed image")
    require(programs(obj, image, linkmap, names) == run["rows"], "changed rows")


def collect(dest):
    path = dest / "observed.json"
    raw = path.read_bytes()
    record = json.loads(raw)
    require(record["status"] == "observed" and record["client"] == digest(CLIENT), "wrong client")
    result = []
    for key, run in record["links"].items():
        src = run["source"]
        file = Path(src["path"])
        body = file.read_bytes()
        data = body[:src["size"]]
        require(sha256(body) == src["sha256"] and sha256(data) == src["input"]
                and select(data) == src["functions"] and data + asserts(src["functions"]) == body
                and digest(file.with_suffix(".o")) == src["rebuilt"], "changed expansion")
        obj = Path(src["object"])
        require(digest(obj) == src["object_sha256"], "changed object")
        verify_link(run, obj, src["functions"])
        edit = run["edit"]
        require(key.startswith("linux_") == (edit is not None), "missing or unexpected Linux edit")
        if edit:
            changed, obj = Path(edit["path"]).read_bytes(), Path(edit["object"])
            require(changed == remove_guard(data) and sha256(changed) == edit["input"]
                    and edit["function"] == select(changed)["uv_mutex_lock"]
                    and digest(obj) == edit["object_sha256"], "changed replacement")
            verify_link(edit, obj, ["uv_mutex_lock"])
        result.append((key, data, run))
    require(result and raw == path.read_bytes(), "empty or changed experiment")
    return sha256(raw), result


def run(args):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    args.out.mkdir(parents=True)
    out = dict(client=digest(CLIENT), links={})
    for win, folder in ((False, args.linux), (True, args.windows)):
        if folder is None:
            continue
        name = "windows" if win else "linux"
        cfg = SimpleNamespace(libuv=args.libuv, windows=win, sysroot=args.sysroot, out=args.out / name)
        for clang in (False, True):
            cc = Build(cfg, clang)
            out["links"][name + "_" + cc.name] = one(cc, folder / cc.name / "audit/inventory.json")
    out["status"] = "observed"
    save(args.out / "observed.json", out)
    collect(args.out)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv checkout")
    cli.add_argument("--linux", type=Path, help="libuv.py build folder")
    cli.add_argument("--windows", type=Path, help="libuv.py Windows build folder")
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    args.out = args.out.resolve()
    if not (args.linux or args.windows) or (args.windows and not args.sysroot):
        cli.error("need --linux and/or --windows with --sysroot")
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
