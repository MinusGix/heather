#!/usr/bin/env python3
"""Replace zlib 1.3.2's LP64 wrapper before its callee. Linux x86-64 only."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

from audit import output_file, symbols
from check import HERE, ROOT, CACHE, ZLIB_SOURCE, check, compilers, heather, require
from compile_commands import Compilation, profile
from migration_proof import inspect, proofs
from migration_types import client_types, declarations
from read import Reader, invoke, sha256, translation_unit
from zlib_audit import selected
from zlib_build import build_library, cases


def heather_objects(out):
    # The wrapper has one internal call. Its provider must be checked
    # against the internal contract, even when the provider came from C.
    info = {}
    for program, entry, obj, header, cert, args in (
        ("size", "compressBound_z", "size.o", "bound.h", "provider.hthr", []),
        ("external/wrapper", "checked_bound", "wrapper.o", "wrapper.h", "caller.hthr", ["--extern", "compressBound_z"]),
    ):
        heather("build", HERE / (program + ".hthr"), "--root", ".", "--export", entry, *args,
                "--obj", out / obj, "--header", out / header, "--proof", out / cert, "--cache", CACHE,
                seconds=1800)
        info.update({name: sha256((out / name).read_bytes()) for name in (obj, header, cert)})
    return info


def imported(private, build, cc):
    """Find the static library member in the real CMake compilation database."""
    db = build / "compile_commands.json"
    found = []
    for i, row in enumerate(json.loads(db.read_bytes())):
        path = Compilation.source(i, row)
        if path == private / "compress.c":
            job = Compilation.from_row(i, row, driver=cc)
            obj = output_file(row, job)
            if "zlibstatic.dir" in obj.parts:
                found.append((i, row, job, obj))
    require(len(found) == 1, f"expected just one static compress.c entry in {db}")
    i, row, job, obj = found[0]
    archive = build / "libz.a"
    body = obj.read_bytes()
    require(invoke(["ar", "t", archive]).splitlines().count(obj.name.encode()) == 1, "ambiguous member")
    require(invoke(["ar", "p", archive, obj.name]) == body, "archive disagrees with object")
    target, std = profile(invoke(job.probe, b"", job.directory))
    require(target == "linux", "requires Linux LP64 headers")
    unit = {"source": str(private / "compress.c"), "database": str(db), "entry": i, "record": row,
            "profile": target, "object": str(obj), "object_sha256": sha256(body),
            "archive_sha256": sha256(archive.read_bytes())}
    tree, expanded = translation_unit(private / "compress.c", target, std, receipt=unit, build=job,
                                      save_input=build / "compress.i")
    table = symbols(obj)
    unit["definitions"] = Reader(tree, target).inventory(expanded)
    for fn in unit["definitions"]:
        fn["symbol"] = table.get(fn["function"])
    selected(build / "checked", unit, tree, expanded)
    unit["interface"] = declarations(tree, expanded)
    return archive, body, unit


def commands(cc, out, private, build, archive):
    client = build / "client" / "main.o"
    client.parent.mkdir()
    compile_args = [cc, "-Wall", "-Wextra", "-Werror", "-O2", "-std=c17", "-fPIE", "-save-temps=obj", "-I", out,
                    "-I", build, "-I", private, "-c", HERE / "zlib_caller.c", "-o", client]
    return client, compile_args, stages(out / "wrapper.o", out / "size.o", archive)


def stages(wrapper, provider, archive):
    # compressBound and compressBound_z are in the same archive member.
    # Redirect references from main without renaming either original definition.
    redirect = [wrapper, "-Wl,--wrap=compressBound,--defsym=__wrap_compressBound=checked_bound"]
    # The control has the same two definitions and a visible alias.
    # Without --wrap it still runs the old inlined calculation.
    return [("original", [archive]), ("mixed", [*redirect, archive]),
            ("replaced", [*redirect, provider]),
            ("control", [wrapper, "-Wl,--defsym=__wrap_compressBound=checked_bound", archive])]


def trial(label, kind, cc, out, private, data):
    build = out / label
    build_library(private, build, cc, "", False, both=True)
    archive, obj, unit = imported(private, build, cc)
    client, compile_args, links = commands(cc, out, private, build, archive)
    subprocess.run(compile_args, check=True)
    original = client.read_bytes()
    # GCC names the .i after the output, Clang after the input.
    saved, = client.parent.glob("*.i")
    expanded = saved.read_bytes()
    interface = client_types(cc, saved, expanded, out)
    match, = re.finditer(rb"uint64_t wrapper = [^;\n]+;\s*uint64_t direct = [^;\n]+;", expanded)
    inputs = [client, archive, out / "wrapper.o", out / "size.o"]
    identity = {p: sha256(p.read_bytes()) for p in inputs}
    results = []
    count = len(data.splitlines())
    for stage, extra in links:
        exe = out / f"{label}-{stage}"
        args = [cc, "-pie", client, *extra, "-o", exe]
        subprocess.run(args, check=True)
        require(all(sha256(p.read_bytes()) == identity[p] for p in inputs), "link inputs changed")
        row = inspect(exe, stage)
        expected = f"{count} pairs passed"
        reply = invoke([exe], data).decode().strip()
        require(reply == expected, (label, stage, reply))
        results.append({**row, "command": list(map(str, args)), "pairs": count})
        print(label, stage, reply, "main", hex(row["main"]["address"]),
              "wrapper", hex(row["outer"]["address"]), "provider", hex(row["inner"]["address"]), flush=True)
    receipt = {"version": invoke([cc, "--version"]).decode().splitlines()[0], "source": unit,
               "client": {"source_sha256": sha256((HERE / "zlib_caller.c").read_bytes()),
                          "expanded": str(saved), "expanded_sha256": sha256(expanded), "span": match.span(),
                          "declarations": match.group().decode("ascii"),
                          "sha256": sha256(original), "compile": list(map(str, compile_args)), "interface": interface},
               "links": results}
    return receipt, (label, kind, obj, original, match.group(), results, unit["interface"], interface)


def tools(extra_gcc):
    def major(cc):
        number = invoke([cc, "-dumpversion"]).strip().split(b".")[0]
        require(number.isdigit(), f"unexpected GCC version for {cc}")
        return int(number)
    (_, gcc), (_, clang) = compilers()
    yield "gcc", "gcc", gcc
    used = {major(gcc)}
    for cc in extra_gcc:
        number = major(cc)
        require(number not in used, f"duplicate GCC {number}")
        used.add(number)
        yield f"gcc{number}", "gcc", cc
    yield "clang", "clang", clang


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="trusted zlib 1.3.2 source directory")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--extra-gcc", action="append", default=[], metavar="CC",
                        help="include another GCC major version (repeatable)")
    opt = parser.parse_args()
    require(Path.cwd() == ROOT, "run from the repository root")
    out = opt.out.resolve()
    require(not out.is_relative_to(opt.source.resolve()), "build outside the zlib source tree")
    require(sha256((opt.source / "compress.c").read_bytes()) == ZLIB_SOURCE, "expected zlib 1.3.2")
    out.mkdir(parents=True)
    private = out / "source"
    shutil.copytree(opt.source, private, ignore=shutil.ignore_patterns(".git", "build"))
    objects = heather_objects(out)
    data = cases().encode()
    (out / "inputs.txt").write_bytes(data)
    receipts, jobs = {}, []
    for label, kind, cc in tools(opt.extra_gcc):
        receipts[label], job = trial(label, kind, cc, out, private, data)
        jobs.append(job)
    require(all(sha256((out / name).read_bytes()) == value for name, value in objects.items()),
            "Heather build artifacts changed")
    certificates = proofs(out, jobs)
    log = {"objects": objects, "inputs_sha256": sha256(data), "builds": receipts, "proofs": {}}
    path = out / "links.json"
    path.write_text(json.dumps(log, indent=2) + "\n")
    # Each compiler gets an independent replay under the CLI's normal
    # wire size limit, including all three links and the control.
    for certificate in certificates:
        wire = certificate.with_suffix(".k1")
        checked = check(certificate, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
        log["proofs"][certificate.stem] = {**checked, "certificate_sha256": sha256(certificate.read_bytes()),
                                           "wire_sha256": sha256(wire.read_bytes())}
        path.write_text(json.dumps(log, indent=2) + "\n")
    print("Checked both calls in", 4 * len(jobs), "complete ELF files, including",
          len(jobs), "controls with an unused replacement.", flush=True)


if __name__ == "__main__":
    main()
