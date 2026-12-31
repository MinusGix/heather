"""Take a completed migrate.py run and link an extern C fn wrapper.

Use trusted build directories only. The typed build assumes a C axiom.
Check the concrete object independently by matching it to the wrapper
whose provider was proved. Keep the default proof check axiom-free.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from field_checks import refuses
from k1 import CACHE, HEATHER, HERE, ROOT, check, heather, require
from migrate import stages, tools
from migration_proof import array, inspect
from migration_types import header_line, line, unit
from read import invoke, sha256

SOURCE = HERE / "external"
PROTOTYPE = "uint64_t checked_bound(uint64_t n);"


def digest(path):
    return sha256(path.read_bytes())


def build(out):
    """Keep the conditional compiler proof separate from the use of its bytes."""
    src = out / "typed.hthr"
    shutil.copyfile(SOURCE / "typed.hthr.in", src)
    # The conditional proof imports typed by name. Its module name
    # should not depend on the spelling of the output directory.
    args = ["check", "--root", out, "--cache", CACHE]
    denied = subprocess.run(["scripts/capped", HEATHER, *args, src], text=True, capture_output=True,
                            env={**os.environ, "CPU_SECONDS": "600"})
    require(denied.returncode == 1 and "forbidden axioms: from_c" in denied.stderr + denied.stdout,
            "expected Heather to reject the C declaration without --allow-axioms")
    (out / "denied.txt").write_text(denied.stdout + denied.stderr)
    proof = out / "conditional.hthr"
    heather("build", src, "--root", out, "--cache", CACHE, "--export", "checked_bound",
            "--obj", out / "typed.o", "--header", out / "typed.h", "--proof", proof,
            "--contract", out / "typed.contract", seconds=1800)
    report = {}
    for path in (src, proof):
        details = json.loads(heather(*args, "--allow-axioms", "--json", path, capture=True, seconds=1800))
        require(details["axioms"] == 1, "expected exactly one external C assumption")
        report[path.name] = {"declarations": details["checked_decls"], "axioms": details["axioms"]}
    require("[presumed] foreign-c compressBound_z:" in (out / "typed.contract").read_text()
            and "External C assumptions" in (out / "typed.h").read_text(), "missing C assumption")
    header_line(out / "typed.h", PROTOTYPE)
    print("Typed declaration and compiler proof each use one axiom")
    return report


def relink(root, out, label, cc, build, data):
    """Reconstruct the links from known inputs, without executing commands from JSON."""
    folder = root / label
    archive = folder / "libz.a"
    client = folder / "client/main.o"
    steps = stages(out / "typed.o", root / "size.o", archive)
    require(invoke([cc, "--version"]).decode().splitlines()[0] == build["version"], "compiler changed")
    require(digest(archive) == build["source"]["archive_sha256"] and digest(client) == build["client"]["sha256"],
            "the library or client object changed")
    # Let this compiler check the header against the standard zlib declarations.
    source = b"""#include "zlib.h"
#include "typed.h"
_Static_assert(_Generic(&checked_bound, uLong (*)(uLong): 1, default: 0), "outer type");
_Static_assert(_Generic(&compressBound_z, uint64_t (*)(uint64_t): 1, default: 0), "callee type");
"""
    probe = [cc, "-std=c17", "-Werror", "-I", out, "-I", folder, "-I", root / "source",
             "-x", "c", "-fsyntax-only", "-"]
    invoke(probe, source)
    linked = []
    for (stage, objects), original in zip(steps, build["links"], strict=True):
        require(stage == original["stage"], "different link order")
        if stage == "original":
            continue
        exe = out / (label + "-" + stage)
        args = [cc, "-pie", client, *objects, "-o", exe]
        invoke(args)
        checked = root / (label + "-" + stage)
        require(digest(checked) == original["sha256"] and exe.read_bytes() == checked.read_bytes(),
                f"{label} {stage} is a different executable")
        record = inspect(exe, stage)
        n = len(data.splitlines())
        require(n == original["pairs"] and invoke([exe], data).decode().strip() == f"{n} pairs passed",
                "wrong result in the relinked program")
        require(digest(exe) == record["sha256"], "executable changed during test")
        linked.append({**record, "command": list(map(str, args)), "pairs": n})
        print(label, stage, "identical executable,", n, "pairs passed")
    require(len(linked) == 3, "expected mixed, replaced and control files")
    return {"command": list(map(str, probe)), "input": source.decode(), "links": linked}


def declarations(typed, label, client):
    """Re-evaluate the new header line in each saved LP64 client's scope."""
    outer = header_line(typed, PROTOTYPE)
    return f"""namespace {label} {{
{unit("consumer", client)}

    fn outer → Headers::Line {{ {line(outer)} }}

    fn inner → Headers::Line {{ {line(client["provider"])} }}

    theorem prototypes: Headers::Client(consumer, outer, inner, typed_header, Second::header) {{
        Headers::Client::mk(Headers::Declared::mk(Refl(), Refl()), Refl(), Refl(), Refl(), Refl(), Refl())
    }}
}}"""


IDENTITY = """    theorem same: typed_object = Proof::file { Refl() }"""

PROVIDER = """    // No declaration of the unproved C function occurs in this module.
    // The concrete provider determines its behavior.
    theorem from_object(
        file, bytes: List<u8>, valid: Provider(file, bytes),
        own: Rights, address: List<u8> → Linear, link: Elf::Linked(typed_object, own, address),
        cpu: ZObject::Supports(own), low: Native::Low(address(b"compressBound_z")),
        loaded: own.Holds(address(b"compressBound_z"), bytes), v: View,
    ): Replaced(own, link.rodata(), address(b"checked_bound"), wrapper_id, v) {
        using_c(file, bytes, valid, own, address, link, cpu, low, loaded, v)
    }

    theorem after_replacement(
        own: Rights, address: List<u8> → Linear, link: Elf::Linked(typed_object, own, address),
        supplied: Elf::Linked(Second::file, own, address), v: View,
    ): Replaced(own, link.rodata(), address(b"checked_bound"), wrapper_id, v) {
        using_heather(own, address, link, supplied, v)
    }"""


def proof(root, out, builds, controls):
    # Import the two axiom-free compiler proofs saved by migrate.py.
    for key in ("caller.hthr", "provider.hthr", "second.hthr"):
        shutil.copyfile(root / key, out / key)
    obj = (out / "typed.o").read_bytes()
    header = out / "typed.h"
    prefix = (SOURCE / "composed.hthr.in").read_text() + "\nnamespace C::External::Typed {"
    start = [prefix, array("typed_object", obj), IDENTITY, array("typed_header", header.read_bytes())]
    cases = [declarations(header, label, item["client"]["interface"]) for label, item in builds.items()]
    path = out / "concrete.hthr"
    wire = path.with_suffix(".k1")
    path.write_text("\n\n".join([*start, PROVIDER, *cases, "}"]) + "\n")
    heather("fmt", "--write", "--quiet", path, seconds=600)
    report = check(path, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    if controls:
        # Change the binding in the undefined symbol, keeping the call
        # instruction and the size of the name. Never link this file.
        require(obj.count(b"compressBound_z") == 1, "unexpected symbol count")
        corrupt = obj.replace(b"compressBound_z", b"compressBound_x")
        wrong = "\n\n".join([prefix, array("typed_object", corrupt), IDENTITY, "}"]) + "\n"
        refuses(out / "wrong_symbol.hthr", wrong, "same")
        x = cases[0]
        # Keep the claimed prototype and move its occurrence by one byte.
        actual = header_line(header, PROTOTYPE)
        other = {**actual, "offset": actual["offset"] + 1}
        wrong = x.replace(line(actual), line(other))
        require(wrong != x, "missing header line")
        refuses(out / "wrong_header.hthr", "\n\n".join([*start, wrong, "}"]) + "\n", "prototypes")
        print("Rejected another relocation symbol and an incorrect header offset")
    return {**report, "wire_sha256": digest(wire), "proof_sha256": digest(path)}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("migration", type=Path, help="trusted migrate.py output with proofs")
    cli.add_argument("--out", type=Path, required=True, help="new directory inside this checkout")
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--extra-gcc", action="append", default=[], metavar="CC")
    opt = cli.parse_args()
    try:
        root, out = opt.migration.resolve(), opt.out.resolve()
        require(Path.cwd() == ROOT and out.is_relative_to(ROOT), "run in the Heather checkout and save within it")
        manifest = root / "links.json"
        before = digest(manifest)
        record = json.loads(manifest.read_bytes())
        targets = {label: cc for label, _, cc in tools(opt.extra_gcc)}
        require(targets.keys() == record["builds"].keys(), "supply the same compiler list as the migration")
        data = (root / "inputs.txt").read_bytes()
        require(sha256(data) == record["inputs_sha256"], "test inputs changed")
        for name, saved in record["objects"].items():
            require(digest(root / name) == saved, "a migration input changed")
        for label in targets:
            key = label + "_link"
            result = record["proofs"][key]
            replay = result["arena"]
            require(result["axioms"] == replay["axioms"] == 0 and not replay["unfinished"]
                    and not replay["dependent"] and replay["entries"] > 0
                    and digest(root / (key + ".hthr")) == result["certificate_sha256"]
                    and digest(root / (key + ".k1")) == result["wire_sha256"], "check the migration first")
        out.mkdir(parents=True)
        typed = build(out)
        require((out / "typed.o").read_bytes() == (root / "wrapper.o").read_bytes(),
                "the typed object differs from the checked wrapper")
        files = {name: digest(out / name) for name in ("typed.o", "typed.h", "typed.hthr",
                                                       "conditional.hthr", "typed.contract")}
        links = {name: relink(root, out, name, cc, record["builds"][name], data) for name, cc in targets.items()}
        checked = proof(root, out, record["builds"], opt.controls)
        require(before == digest(manifest) and all(digest(out / f) == h for f, h in files.items()),
                "inputs changed")
        receipt = {"migration_sha256": before, "artifacts": files, "conditional": typed, "builds": links,
                   "proof": checked}
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print("Independent check of the concrete wrapper used no axioms")
    except (RuntimeError, TypeError, ValueError, KeyError, OSError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
