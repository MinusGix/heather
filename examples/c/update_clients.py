#!/usr/bin/env python3
"""Link all GCC and Clang choices for the timer caller, store and read.

The two functions share one archive member. Give only the *other*
definitions fresh names in each copy. Keep both public names in the C
caller, both original function bodies and the rest of libuv intact.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

from flag_clients import digest, direct
from k1 import HERE, ROOT, require, verify_replay
from libuv import Build
from linked_image import Image
from object_tables import coff, elf
from read import invoke, sha256
from relay import code
from roundtrip import CALLER, READ, WRITE, prove

STOP = "uv_stop"


def split(obj, role, out, windows):
    """No rewriting of either selected instruction stream is allowed."""
    rows = invoke(["nm", "-g", "--defined-only", obj]).decode("ascii").splitlines()
    names = {}
    for row in rows:
        _, kind, symbol = row.split()
        require(kind == "T" and symbol.startswith("uv_") and symbol not in names, "unexpected definition")
        names[symbol] = role + "_" + symbol
    require({WRITE, READ} <= names.keys(), "expected both timer functions in one member")
    rename = {k: v for k, v in names.items() if (k == WRITE) == (role == "reader")}
    prefix = out / role
    table = prefix.with_suffix(".txt")
    table.write_text("".join(f"{a} {b}\n" for a, b in sorted(rename.items())))
    dest = prefix.with_suffix(obj.suffix)
    command = ["objcopy", "--redefine-syms=" + str(table), str(obj), str(dest)]
    invoke(command)

    def text(file):
        data = file.read_bytes()
        pos, length = (coff if windows else elf)(data)[2:4]
        require(length and pos + length <= len(data), "missing .text section")
        return data[pos:pos + length]

    before, after = text(obj), text(dest)
    # GNU objcopy may pad the end of a Clang COFF section to 16 bytes.
    # Check every original byte, and only allow the exact zero padding.
    padding = (-len(before)) % 16 if windows and before != after else 0
    require(before + bytes(padding) == after, "renaming changed the instructions")
    return dict(path=str(dest), sha256=digest(dest), command=command, renamed=rename,
                text_sha256=sha256(before), padding=padding)


def provider(inputs, cc, out, windows):
    inventory = Path(inputs["inventory"])
    require(digest(inventory) == inputs["sha256"], "inventory changed")
    builds = json.loads(inventory.read_bytes())
    units = {u["object"]: u for u in builds}
    directories = {Path(units[u["object"]]["build"]["directory"]) for u in inputs["units"]}
    root, = directories
    lib = root / "libuv.a"
    members = invoke(["ar", "t", lib]).splitlines()
    functions = {}
    timer = None
    for u in inputs["units"]:
        file = Path(u["object"])
        require(Path(u["preprocess"][0]).resolve() == Path(cc.cc).resolve()
                and u["abi"] == ("windows" if windows else "sysv"), "wrong target or compiler")
        require(members.count(file.name.encode()) == 1 and digest(file) == u["object_sha256"]
                == sha256(invoke(["ar", "p", lib, file.name])), f"changed member {file}")
        for row in u["assignments"]:
            if row["name"] not in (WRITE, STOP):
                continue
            name = row["name"]
            require(name not in functions, "duplicate function " + name)
            base = dict(unit=u["id"], object=str(file), sha256=u["object_sha256"])
            functions[name] = dict(**base, code="".join(row["machine"]["lines"]), theorem=row["theorem"])
            if name == WRITE:
                timer = file
                getter, = (g for g in row["getters"] if g["function"] == READ)
                symbol = getter["symbol"]
                off = symbol["file_offset"]
                raw = file.read_bytes()[off:off + symbol["size"]]
                require(len(raw) == symbol["size"] and sha256(raw) == symbol["raw_sha256"], "getter changed")
                functions[READ] = dict(**base, code=raw.hex(), theorem=getter["theorem"])
    require(functions.keys() == {WRITE, READ, STOP}, "missing update or getter")
    out.mkdir()
    parts = {role: split(timer, role, out, windows) for role in ("writer", "reader")}
    return dict(library=str(lib), sha256=digest(lib), functions=functions, **parts)


def compile_client(cc, out):
    """Build the wrapper from the same preprocessed bytes that go into the proof."""
    common = [cc.cc, *cc.flags, "-std=gnu11", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror", "-O2"]
    inc = "-I" + str(cc.source / "include")
    client = out / ("client" + cc.object)
    wrapper = out / ("roundtrip" + cc.object)
    expanded = out / "roundtrip.i"
    commands = [
        [*common, inc, "-c", str(HERE / "update/client.c"), "-o", str(client)],
        [*common, inc, "-E", str(HERE / "update/roundtrip.c"), "-o", str(expanded)],
        [*common, "-x", "cpp-output", "-c", str(expanded), "-o", str(wrapper)],
    ]
    for command in commands:
        invoke(command)
    matches = list(re.finditer(rb"^uint64_t\s+set_and_get\s*\([^{}]+\)\s*\{[^{}]+\}", expanded.read_bytes(), re.M))
    require(len(matches) == 1, "expected one wrapper")
    return dict(commands=commands, files={str(p): digest(p) for p in (client, wrapper, expanded)},
                objs=[str(client), str(wrapper)], source=str(expanded), span=matches[0].span(),
                body_sha256=sha256(matches[0][0]))


def observe(exe, windows, w, r):
    """Measure one call of the setter followed by a tail jump to the getter."""
    image = Image(exe, "windows" if windows else "linux")
    start = code(image, CALLER, 26 if windows else 18)
    raw = bytes.fromhex(start["bytes"])
    back = 13 if windows else 9
    form = "sysv" if not windows else "shadow_b" if raw[0] == 0x53 else "shadow_s"
    result = dict(start=start, form=form)
    for op, size, operand, obj, fn, dest in ((0xe8, back, "call", w, WRITE, "inner"),
                                             (0xe9, len(raw), "jump", r, READ, "outer")):
        expected = obj["functions"][fn]["code"]
        measured = code(image, fn, len(expected) // 2)
        step = int.from_bytes(raw[size - 4:size], "little", signed=True)
        require(raw[size - 5] == op and step >= 0 and start["address"] + size + step == measured["address"]
                and measured["bytes"] == expected, "wrong branch or bytes for " + fn)
        result[operand] = step
        result[dest] = measured
    info = {"functions": {name: {"machine": {"instructions": [body]}} for name, body in
                          [(CALLER, start["bytes"]), (STOP, r["functions"][STOP]["code"])]}}
    main = direct(exe, windows, info, {CALLER: 1, STOP: 1})
    require(main["sha256"] == image.identity()["sha256"], "image changed")
    return {**result, **main}


def clients(path, cfg):
    opts = argparse.Namespace(libuv=cfg.libuv, sysroot=cfg.sysroot, out=cfg.out, windows=cfg.windows)
    out = cfg.out.resolve()
    path = path.resolve()
    record = json.loads(path.read_bytes())
    verify_replay(path.parent, "updates", record["proof"])
    sources, tools, wrappers = {}, {}, {}
    for clang, item in zip((False, True), record["builds"].values(), strict=True):
        cc = Build(opts, clang)
        tools[cc.name] = cc
        sources[cc.name] = provider(item, cc, cc.dest, opts.windows)
        wrappers[cc.name] = compile_client(cc, cc.dest)
    rows = []
    for caller, cc in tools.items():
        built = wrappers[caller]
        for writer, w in sources.items():
            for reader, r in sources.items():
                pair, = (p for p in record["pairs"] if (p["setter"], p["getter"], p["writer"], p["reader"])
                         == (WRITE, READ, w["functions"][WRITE]["unit"], r["functions"][READ]["unit"]))
                exe = out / (f"{caller}-{writer}-{reader}" + cc.suffix)
                command = [cc.cc, *cc.flags, *built["objs"], w["writer"]["path"], r["reader"]["path"],
                           r["library"], *cc.link, *cc.libraries, "-o", str(exe)]
                invoke(command)
                expected = {**built["files"], r["library"]: r["sha256"], w["writer"]["path"]: w["writer"]["sha256"],
                            r["reader"]["path"]: r["reader"]["sha256"]}
                require(all(digest(Path(x)) == h for x, h in expected.items()), "link inputs changed")
                result = observe(exe, opts.windows, w, r)
                output = invoke([*cc.runner, exe]).decode("ascii").splitlines()
                require(output == ["65543 timer round trips, stop flag 0 1 0"] and digest(exe) == result["sha256"],
                        f"unexpected result for {exe}")
                rows.append(dict(**result, caller=caller, writer=writer, reader=reader, theorem=pair["theorem"],
                                 link=command, result=output[0]))
                print(caller, writer, reader, output[0], flush=True)
    return dict(receipt=str(path), receipt_sha256=digest(path), builds=sources, wrappers=wrappers, clients=rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv 1.52.1 tree")
    cli.add_argument("updates", type=Path, help="updates.py output for GCC then Clang on one target")
    cli.add_argument("--windows", action="store_true", help="run MinGW-w64 clients under Wine")
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot for Clang")
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    cli.add_argument("--prove", action="store_true", help="prove the eight linked wrapper calls and replay")
    cli.add_argument("--controls", action="store_true", help="reject three changed caller claims")
    cfg = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run from the Heather checkout")
        require(cfg.windows == bool(cfg.sysroot), "use --sysroot with --windows")
        require(not cfg.controls or cfg.prove, "controls need --prove")
        cfg.out.mkdir(parents=True)
        report = clients(cfg.updates / "receipt.json", cfg)
        path = cfg.out / "clients.json"
        path.write_text(json.dumps(report, indent=2) + "\n")
        if cfg.prove:
            report["proof"] = prove(cfg.out.resolve(), report, cfg.controls)
            path.write_text(json.dumps(report, indent=2) + "\n")
    except (RuntimeError, TypeError, ValueError, KeyError, OSError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
