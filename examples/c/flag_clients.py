#!/usr/bin/env python3
"""Compare four checked libuv builds, then exercise the public API.

Use the flags.py results and their original, trusted CMake archives.
All four client and archive pairings per platform run. Windows uses Wine.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess

from k1 import HERE, ROOT, require
from libuv import Build
from linked_image import Image
from read import invoke, sha256

# Number of direct calls in observe.c, all made once.
CALLS = {"uv_is_active": 4, "uv_has_ref": 4, "uv_is_readable": 1,
         "uv_is_writable": 1, "uv_udp_using_recvmmsg": 2}
ROLES = ("linux_gcc", "linux_clang", "windows_gcc", "windows_clang")


def digest(f):
    return sha256(f.read_bytes())


def archive(folder, windows, options, clang):
    receipt = (folder / "receipt.json").read_bytes()
    data = json.loads(receipt)
    proof = data["proof"]
    require(not proof["axioms"] and not any(proof["arena"][k] for k in ("axioms", "unfinished", "dependent"))
            and proof["arena"]["entries"] and proof["sha256"] == digest(folder / "flags.hthr"),
            "expected a checked flags.py report")
    units = data["units"]
    location, = {Path(u["build"]["directory"]) for u in units}
    library = location / "libuv.a"
    members = invoke(["ar", "t", library]).splitlines()
    opt = argparse.Namespace(libuv=options.libuv, out=options.out, windows=windows, sysroot=options.sysroot)
    build = Build(opt, clang)
    rows = {}
    for unit in units:
        require(unit["abi"] == ("windows" if windows else "sysv") and
                Path(unit["preprocess"][0]).resolve() == Path(build.cc).resolve(), "wrong target or compiler")
        obj = Path(unit["object"])
        require(members.count(obj.name.encode()) == 1 and
                sha256(invoke(["ar", "p", library, obj.name])) == unit["object_sha256"] == digest(obj),
                "expected exactly the checked archive member")
        for symbol in unit["functions"]:
            name = symbol["id"]
            require(name not in rows, "duplicate symbol " + name)
            rows[name] = symbol
    require(CALLS.keys() <= rows.keys(), "include all five functions")
    build.library = library
    return build, {"library": str(library), "sha256": digest(library), "receipt_sha256": sha256(receipt),
                   "proof_sha256": proof["sha256"], "functions": {n: rows[n] for n in CALLS}}


def direct(exe, windows, info, counts=CALLS):
    """A binutils cross-check of the calls and the loaded bytes, outside the kernel."""
    image = Image(exe, "windows" if windows else "linux")
    listing = invoke(["objdump", "-dw", "--disassemble=main", exe])
    calls = {}
    for m in re.finditer(rb"^\s*([0-9a-f]+):\s+e8(?:\s+[0-9a-f]{2}){4}\s+callq?\s", listing, re.M):
        pc = int(m[1], 16)
        _, raw = image.block(pc, 5, b"CODE")
        require(raw[0] == 0xe8, "expected near call")
        dest = pc + 5 + int.from_bytes(raw[1:], "little", signed=True)
        calls.setdefault(dest, []).append(pc)
    sites = {}
    for name, count in counts.items():
        addr = image.address(name)
        expected = bytes.fromhex("".join(info["functions"][name]["machine"]["instructions"]))
        offset, code = image.block(addr, len(expected), b"CODE")
        require(code == expected and len(calls.get(addr, [])) == count, "unexpected code or calls for " + name)
        sites[name] = {"address": addr, "offset": offset, "code": code.hex(), "calls": calls[addr]}
    return {**image.identity(), "sites": sites}


def expected(row, flags):
    if "constant" in row:
        return row["constant"]
    first, *excepted = row["masks"]
    return int(bool(flags & first) and not any(flags & m for m in excepted))


def observed(output, info):
    lines = output.decode("ascii").splitlines()
    keys = ["udp", "initial", "started", "unref", "stopped", "pipe"]
    require([line.split()[0] for line in lines] == keys, "unexpected client output")
    rows = {}
    for line in lines:
        event, flags, *rest = line.split()
        word = int(flags, 16)
        if event == "udp":
            off, requested, on = rest
            cases = [("uv_udp_using_recvmmsg", word, int(off)),
                     ("uv_udp_using_recvmmsg", int(requested, 16), int(on))]
        else:
            names = ("uv_is_readable", "uv_is_writable") if event == "pipe" else ("uv_is_active", "uv_has_ref")
            cases = [(name, word, int(answer)) for name, answer in zip(names, rest, strict=True)]
        for name, x, answer in cases:
            require(answer == expected(info["functions"][name], x), f"unexpected {name} result on {x:#x}")
        rows[event] = cases
    return rows


def clients(out, sources, builds):
    rows = []
    for windows in (False, True):
        for caller, tool in builds.items():
            if windows != caller.startswith("windows"):
                continue
            src = HERE / "flags/observe.c"
            client = out / (caller + tool.object)
            cc = [tool.cc, *tool.flags, "-std=gnu11", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror", "-O2",
                  "-I" + str(tool.source / "include"), "-c", str(src), "-o", str(client)]
            invoke(cc)
            before = digest(client)
            for provider, b in builds.items():
                if windows != provider.startswith("windows"):
                    continue
                exe = out / (caller + "_calls_" + provider + tool.suffix)
                args = [tool.cc, *tool.flags, str(client), str(b.library), *tool.link, *tool.libraries, "-o", str(exe)]
                invoke(args)
                info = sources[provider]
                require(digest(b.library) == info["sha256"] and digest(client) == before, "inputs changed")
                record = direct(exe, windows, info)
                result = observed(invoke([*tool.runner, exe.resolve()]), info)
                require(digest(exe) == record["sha256"], "the executed file changed")
                rows.append({**record, "client": caller, "provider": provider, "compile": cc, "link": args,
                             "client_sha256": before, "results": result})
                print(caller, "calls", provider, "requested UDP", result["udp"][1][1:], flush=True)
    require(len(rows) == 8, "incomplete link matrix")
    # Compare states as observed. A different word in the handle could
    # explain different answers even if both systems tested the same bit.
    linux, windows = rows[0]["results"], rows[-1]["results"]
    for row in rows:
        expected = windows if row["client"].startswith("windows") else linux
        require(row["results"] == expected, "the two compilers disagree on a client observation")
    changes = []
    for event, cases in linux.items():
        for (name, x, a), (other, y, b) in zip(cases, windows[event], strict=True):
            require((name, x) == (other, y), "cannot compare platform results on different inputs")
            if a != b:
                changes.append((event, name, x, a, b))
    require(changes == [("udp", "uv_udp_using_recvmmsg", 0x04000008, 1, 0)],
            f"expected the libuv 1.52.1 UDP observation, got {changes}")
    return rows


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="libuv 1.52.1 source tree")
    cli.add_argument("--linux", required=True, nargs=2, type=Path, metavar=("GCC", "CLANG"))
    cli.add_argument("--windows", required=True, nargs=2, type=Path, metavar=("GCC", "CLANG"))
    cli.add_argument("--sysroot", type=Path, required=True, help="MinGW-w64 sysroot for Clang")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--prove", action="store_true", help="check the cross-build comparisons and replay them")
    cli.add_argument("--controls", action="store_true", help="also reject two wrong cross-build claims")
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run from the Heather root")
        require(not opt.controls or opt.prove, "controls need --prove")
        out = opt.out.resolve()
        out.mkdir(parents=True)
        builds, sources = {}, {}
        folders = dict(zip(ROLES, [*opt.linux, *opt.windows], strict=True))
        for role, folder in folders.items():
            builds[role], sources[role] = archive(folder, role.startswith("windows"), opt, role.endswith("clang"))
        rows = clients(out, sources, builds)
        report = {"source_sha256": digest(HERE / "flags/observe.c"), "builds": sources, "clients": rows}
        path = out / "comparison.json"
        path.write_text(json.dumps(report, indent=2) + "\n")
        if opt.prove:
            from flag_compare import compare
            report["proof"] = compare(out, sources, folders, opt.controls)
            path.write_text(json.dumps(report, indent=2) + "\n")
    except (RuntimeError, TypeError, ValueError, KeyError, OSError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
