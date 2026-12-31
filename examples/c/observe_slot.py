#!/usr/bin/env python3
"""Run the same assembly caller with libuv and two CompCert providers.

Use trusted local inputs from error_edit.py and rocq/translate.py.
Compare the C result and an extra observation made in assembly.
"""

import argparse
import json
from pathlib import Path
import subprocess

from error_edit import NAME, digest, verify
from footprint import hints
from k1 import HERE, ROOT, check, heather, require
from linked_image import Image
from read import invoke, sha256
import scalar_ast
from scalar_frame import controls, proof
from scalar_link import observe
from scalar_proof import theorem

CALLER = HERE / "scalar" / "observe_slot.S"
CLIENT = HERE / "scalar" / "observe_slot.c"


def compile_slice(opt, model, name):
    """CompCert uses modular negation. Keep this choice distinct from the flags of the other builds."""
    source = opt.models / (name + ".c")
    body = source.read_bytes()
    require(body.endswith(b"\n") and sha256(body[:-1]) == model["inputs"][name], "changed C definition")
    pp, obj = opt.out / (name + ".i"), opt.out / (name + ".o")
    cc = str(opt.compcert / "ccomp")
    cpp = [cc, "-std=c18", "-O2", "-E", "-o", str(pp), source.name]
    invoke(cpp, cwd=opt.models)
    data = pp.read_bytes()
    require(data.endswith(body) and data.count(body) == 1, "definition changed under the CompCert preprocessor")
    cmd = [cc, "-std=c18", "-O2", "-c", str(pp), "-o", str(obj)]
    invoke(cmd)
    require(data == pp.read_bytes() and source.read_bytes() == body, "input changed during compilation")
    f = scalar_ast.select(data, (len(data) - len(body), len(data) - 1), NAME, "linux", "c17")
    steps = hints(obj)
    f["machine"] = dict(start=0, lines=[steps[i][0].hex() for i in sorted(steps)], cmov=True)
    unit = dict(compiler="compcert", group=name, entry="CC" + name, saves=True, abi="sysv", mode="wrap",
                source=str(source), source_sha256=digest(source), expansion=str(pp), input_sha256=sha256(data),
                object=str(obj), object_sha256=digest(obj), functions=[f], preprocess=cpp,
                build=dict(arguments=cmd, version=invoke([cc, "-version"]).decode().strip()))
    f["theorem"] = theorem(unit, 0)
    return unit


def measure(unit, path):
    row = observe(unit, path, "observe_slot")
    image = Image(path, "linux")
    pc = image.address(row["caller"])
    offset, code = image.block(pc, 30, b"CODE")
    require(image.identity()["sha256"] == row["sha256"], "changed linked file")
    return dict(**row, start=pc, observer=code.hex(), observer_offset=offset)


def link(opt, units, libraries, client):
    cc = next(u["build"]["arguments"][0] for u in units if u["compiler"] == client)
    objects = []
    for src in (CALLER, CLIENT):
        obj = opt.out / (client + src.suffix + ".o")
        flags = ["-std=c17", "-O2", "-Wall", "-Wextra", "-Werror"] if src == CLIENT else []
        cmd = [cc, *flags, "-c", str(src), "-o", str(obj)]
        invoke(cmd)
        objects.append(dict(command=cmd, source_sha256=digest(src), object=str(obj), object_sha256=digest(obj)))
    images = []
    for u in units:
        name = client + "_calls_" + u["compiler"] + "_" + u["group"]
        exe = opt.out / name
        extra = [] if u["saves"] else [libraries[u["compiler"]], "-lpthread", "-ldl", "-lrt", "-lm"]
        cmd = [cc, *(o["object"] for o in objects), u["object"], *extra, "-o", str(exe)]
        invoke(cmd)
        row = measure(u, exe)
        output = invoke([str(exe)]).decode().strip()
        expected = 65544 if u["saves"] else 0
        require(output == f"65544 translations, {expected} nonzero slots" and digest(exe) == row["sha256"],
                "unexpected observer output or changed executable")
        images.append(dict(**row, client=client, inputs=objects, link=cmd, output=output))
        print(name, output, flush=True)
    return images


def run(opt):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    opt.compcert, opt.models, opt.out = opt.compcert.resolve(), opt.models.resolve(), opt.out.resolve()
    opt.out.mkdir(parents=True)
    first, second = opt.edit / "receipt.json", opt.models / "receipt.json"
    data, models = first.read_bytes(), second.read_bytes()
    edit, model = json.loads(data), json.loads(models)
    require(sha256(data) == model["receipt_sha256"] and digest(HERE / "rocq/Translate.v") == model["proof_sha256"],
            "different prior comparison or Clight proof")
    verify(opt.edit, edit)
    units = [dict(u, saves=False) for u in edit["units"] if u["group"] != "edited"]
    require(len(units) == 4 and units[0]["group"] == "original", "expected all four total Linux providers")
    for name in ("original", "edited"):
        require(digest(opt.models / (name + ".v")) == model["exports"][name]["sha256"], "changed Clight input")
        units.append(compile_slice(opt, model, name))
    libraries = {a["compiler"]: a["path"] for a in edit["archives"]}
    images = [row for client in ("gcc", "clang") for row in link(opt, units, libraries, client)]
    text, pairs = proof(units, images)
    report = dict(edit_sha256=sha256(data), models_sha256=sha256(models), units=units, images=images, pairs=pairs)
    result = opt.out / "receipt.json"
    result.write_text(json.dumps(report, indent=2) + "\n")
    src, wire = opt.out / "proof.hthr", opt.out / "proof.k1"
    src.write_text(text)
    heather("fmt", "--write", "--quiet", src, seconds=600)
    checked = check(src, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    require(data == first.read_bytes() and models == second.read_bytes(), "prior comparison changed")
    verify(opt.edit, edit)
    by_entry = {u["entry"]: u for u in units}
    for u in units:
        require(digest(u["object"]) == u["object_sha256"] and digest(u["expansion"]) == u["input_sha256"]
                and digest(u["source"]) == u["source_sha256"], "changed provider inputs")
    for row in images:
        require(all(row[k] == value for k, value in measure(by_entry[row["unit"]], Path(row["image"])).items()),
                "changed observation")
        for o, path in zip(row["inputs"], (CALLER, CLIENT), strict=True):
            require(o["source_sha256"] == digest(path) and o["object_sha256"] == digest(o["object"]),
                    "changed client inputs")
    if opt.controls:
        report["rejected"] = controls(opt.out, units, images)
        print("Rejected", ", ".join(report["rejected"]))
    report["proof"] = dict(checked, certificate_sha256=digest(src), wire_sha256=digest(wire))
    result.write_text(json.dumps(report, indent=2) + "\n")
    print(len(images), "links,", len(pairs), "pairs of agreeing C results and differing stack observations")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("compcert", type=Path, help="CompCert x86_64-linux tree built with ccomp")
    cli.add_argument("edit", type=Path, help="output of error_edit.py")
    cli.add_argument("models", type=Path, help="output of rocq/translate.py")
    cli.add_argument("--controls", action="store_true", help="require three false linked claims to fail")
    cli.add_argument("--out", type=Path, required=True)
    try:
        run(cli.parse_args())
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
