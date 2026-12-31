#!/usr/bin/env python3
"""Check the effect of one return-expression edit on libuv for Linux x86-64.

Use a trusted checkout and both existing builds from libuv.py. Compile
only fresh copies in the output directory. This reproduces a particular
compiler observation, so a different toolchain may give different bytes.
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from compile_commands import Compilation
from error_edit_proof import statements
from k1 import HERE, ROOT, check, heather, require
from libuv import Build
from read import invoke, sha256
from scalar_clients import provider
from scalar_link import observe
from scalar_proof import theorem
from scalar_select import checked, existing

BEFORE = b"return sys_errno <= 0 ? sys_errno : -sys_errno;"
AFTER = b"return -(sys_errno < 0 ? -sys_errno : sys_errno);"
NAME = "uv_translate_sys_error"
CLIENT = HERE / "scalar" / "observe.c"


def digest(p):
    return sha256(Path(p).read_bytes())


def edited(root, build, src):
    """Keep the other preprocessor choices and the include path of the original file."""
    database = build / "compile_commands.json"
    job = Compilation.select(database, src)
    require(job.cpp[1] == "-E" and Path(job.cpp[-1]) == src and job.cpp[2:-1] == job.argv[1:-4]
            and job.argv[-4] == "-o" and job.argv[-2:] == ["-c", str(src)], "expected the libuv CMake compilation")
    data = src.read_bytes()
    require(data.count(BEFORE) == 1, "expected libuv's original return statement")
    root.mkdir()
    change = root / "core.c"
    change.write_bytes(data.replace(BEFORE, AFTER))
    yield "original", database, src
    for label, flags in [("edited", []), ("wrap", ["-fwrapv"])]:
        obj = root / (label + ".o")
        cmd = [job.cpp[0], *job.cpp[2:-1], "-iquote", str(src.parent), *flags, "-c", str(change), "-o", str(obj)]
        invoke(cmd, cwd=job.directory)
        row = dict(directory=str(job.directory), file=str(change), arguments=cmd, output=str(obj))
        db = root / (label + ".json")
        db.write_text(json.dumps([row], indent=2) + "\n")
        yield label, db, change


def variants(opt, record, tool):
    src = tool.source / "src/unix/core.c"
    units = []
    for label, db, path in edited(tool.dest, opt.build / tool.name, src):
        index = len(record["units"])
        u, b = existing(path, db, None, index, opt.out, NAME, [])
        require(u and u["abi"] == "sysv" and u["mode"] == ("wrap" if label == "wrap" else "strict"),
                "expected one Linux scalar definition in each object")
        f, = u["functions"]
        require(f["id"] == NAME, "wrong function")
        f["theorem"] = theorem(u, 0)
        if label == "edited":
            f["witnesses"] = [0, 0, 2 ** 31, 0]
        u.update(group=label, compiler=tool.name)
        record["units"].append(u)
        record["builds"].append(dict(b, group=label))
        units.append(u)
    original, changed, _ = units
    require(Path(original["object"]).read_bytes() == Path(changed["object"]).read_bytes(),
            "this compiler emitted a different object")
    archive = provider(original, True)
    print(tool.name, "identical original and edited objects,", Path(changed["object"]).stat().st_size, "bytes",
          flush=True)
    return dict(path=str(archive), sha256=digest(archive), compiler=tool.name, entries=[u["entry"] for u in units])


def links(opt, record, client):
    obj = opt.out / (client.name + ".o")
    cc = [client.cc, "-I" + str(client.source / "include"), "-std=gnu11", "-O1", "-fno-unroll-loops",
          "-Wall", "-Wextra", "-Werror", "-c", str(CLIENT), "-o", str(obj)]
    invoke(cc)
    caller = digest(obj)
    for archive in record["archives"]:
        first = None
        for key in archive["entries"]:
            u, = (u for u in record["units"] if u["entry"] == key)
            exe = opt.out / (client.name + "_calls_" + u["compiler"] + "_" + u["group"])
            # Supply the object before the archive, including on the control build.
            cmd = [client.cc, str(obj), u["object"], archive["path"], *client.libraries, "-o", str(exe)]
            invoke(cmd)
            r = observe(u, exe)
            require(digest(obj) == caller and digest(archive["path"]) == archive["sha256"]
                    and digest(u["object"]) == u["object_sha256"], "link input changed")
            record["images"].append(dict(r, client=client.name, caller_object=str(obj), caller_sha256=caller,
                                         compile=cc, link=cmd,
                                         variant=u["group"], compiler=u["compiler"], calls=0))
            if u["group"] == "original":
                first = exe
            if u["group"] == "edited":
                # Do not request the undefined C call at INT_MIN. Compare the whole executable instead.
                require(exe.read_bytes() == first.read_bytes(), "different executables for the source edit")
            else:
                output = invoke([str(exe)]).decode().strip()
                require(output == "65544 translations and 6 size and descriptor calls"
                        and digest(exe) == r["sha256"], "unexpected result or changed executable")
                record["images"][-1].update(output=output, calls=65550)
            print(exe.name, len(r["sites"]), "sites,", r["sha256"][:16], flush=True)


def verify(folder, record):
    """Re-read the files, including the caller and all direct transfer measurements."""
    entries = checked(folder, record)
    units = record["units"]
    require(digest(CLIENT) == record["client_sha256"], "changed client")
    for a in record["archives"]:
        require(digest(a["path"]) == a["sha256"], "changed archive")
        old, new, wrap = (u for u in units if u["compiler"] == a["compiler"])
        require([old["entry"], new["entry"], wrap["entry"]] == a["entries"] and
                [old["group"], new["group"], wrap["group"]] == ["original", "edited", "wrap"],
                "changed comparison order")
        data = Path(old["source"]).read_bytes()
        require(data.count(BEFORE) == 1 and data.replace(BEFORE, AFTER) == Path(new["source"]).read_bytes()
                and new["source"] == wrap["source"] and old["object_sha256"] == new["object_sha256"],
                "different edit or object")
    images = {}
    for r in record["images"]:
        u, = (u for u in units if u["entry"] == r["unit"])
        require(r["compiler"] == u["compiler"] and r["variant"] == u["group"]
                and digest(r["caller_object"]) == r["caller_sha256"], "different client or provider")
        key = r["client"], u["compiler"], u["group"]
        require(key not in images, "duplicate linked image")
        actual = observe(u, Path(r["image"]))
        images[key] = actual["sha256"]
        require(actual["sha256"] == r["sha256"] and actual["caller"] == r["caller"]
                and len(actual["sites"]) == len(r["sites"])
                and all(s.items() <= t.items() for s, t in zip(actual["sites"], r["sites"])),
                "different transfer or linked image")
    compilers = {"gcc", "clang"}
    require(len(images) == 12 and {a["compiler"] for a in record["archives"]} == compilers
            and all(images[c, p, "original"] == images[c, p, "edited"] and images[c, p, "wrap"]
                    for c in compilers for p in compilers), "incomplete or different executable pairs")
    before = deepcopy(record["images"])
    text, claims = statements(units, before)
    require(before == record["images"] and sha256(text.encode()) == record["proposal_sha256"]
            and claims == record["claims"], "different proof inputs or claims")
    return entries


def controls(folder, record):
    """Change one observation in memory, leaving all original files untouched."""
    trials = [("relative call", ("images", 0, "sites", 0, "pc"), 0, "different transfer"),
              ("compiler", ("images", 1, "compiler"), "clang", "different client"),
              ("policy", ("units", 1, "mode"), "wrap", "overflow policy"),
              ("object", ("units", 1, "object_sha256"), "0" * 64, "different build"),
              ("theorem", ("claims", "preserved_by_code", 0, "theorem"), "Edit0::refuted", "different proof")]
    for label, path, value, error in trials:
        revised = dest = deepcopy(record)
        for key in path[:-1]:
            dest = dest[key]
        dest[path[-1]] = value
        try:
            verify(folder, revised)
        except RuntimeError as exc:
            require(error in str(exc), (label, str(exc)))
        else:
            raise RuntimeError("accepted a changed " + label)
    return [t[0] for t in trials]


def run(opt):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    opt.windows = False
    opt.build, opt.out = opt.build.resolve(), opt.out.resolve()
    opt.out.mkdir(parents=True)
    record = dict(units=[], builds=[], archives=[], images=[], client_sha256=digest(CLIENT))
    tools = [Build(opt, clang) for clang in (False, True)]
    for tool in tools:
        record["archives"].append(variants(opt, record, tool))
    for client in tools:
        links(opt, record, client)
    path = opt.out / "receipt.json"

    def save():
        path.write_text(json.dumps(record, indent=2) + "\n")

    save()
    proof = opt.out / "proof.hthr"
    wire = opt.out / "proof.k1"
    text, claims = statements(record["units"], record["images"])
    proof.write_text(text)
    heather("fmt", "--write", "--quiet", proof, seconds=600)
    result = check(proof, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    record.update(claims=claims, proposal_sha256=sha256(text.encode()),
                  proof=dict(result, certificate_sha256=digest(proof), wire_sha256=digest(wire)))
    verify(opt.out, record)
    if opt.controls:
        record["rejected"] = controls(opt.out, record)
        print("Rejected changes to", ", ".join(record["rejected"]))
    save()
    print(sum(r["calls"] for r in record["images"]), "observed calls in the total builds,",
          len(claims["preserved_by_code"]), "swaps justified by code and",
          len(claims["preserved_by_source"]), "by source")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv 1.52.1 checkout")
    cli.add_argument("build", type=Path, help="Linux output directory of libuv.py")
    cli.add_argument("--controls", action="store_true", help="also require five inconsistent receipts to fail")
    cli.add_argument("--out", type=Path, required=True)
    try:
        run(cli.parse_args())
    except (OSError, KeyError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
