#!/usr/bin/env python3
"""Exercise libuv's allocator wrappers, using a trusted libuv.py build and its inventory.

The source proof links the four C bodies. The machine proofs follow
registration, a subsequent allocation and the new callback to the
pointer read from the calloc import slot. A separate proof follows
uv__free through the callback and the restoration of errno.
"""

import argparse
import json
from pathlib import Path
import subprocess

from check import literal
from errno_proof import certificate as free_certificate
from k1 import ROOT, check, require
from libuv import Build
from read import sha256, source_text
from registration import certificate, client_source
from resize_build import INSTALL, WRAPPERS, run


def tag(row):
    return row["profile"] + "_" + row["driver"]


def source(out, row, name):
    folder = out / row["driver"]
    data = (folder / "unit.i").read_bytes()
    require(sha256(data) == row["expansion_sha256"], "changed expansion")
    record = row["sources"][name]
    part = data[slice(*record["range"])]
    require(sha256(part) == record["sha256"] and part == (folder / (name + ".i")).read_bytes(),
            "changed definition")
    return part


def definitions(out, row):
    key = tag(row)
    body = []
    for name in WRAPPERS:
        body.append(source_text(key + "_" + name, source(out, row, name)))
    args = ", ".join("Expanded::" + key + "_" + name for name in WRAPPERS)
    body += [
        f'    fn {key} → Texts {{ Texts::mk(b"{row["getter"]}", {args}) }}',
        f"    theorem {key}_proof: Store::Dynamic::Checked({key}) {{\n"
        f"        Store::Dynamic::check({key}, ⟨Refl(), Refl(), Refl(), Refl()⟩)\n    }}",
    ]
    return body


def dispatch(row, *, exercise=True):
    key = tag(row)
    windows = str(row["profile"] == "mingw").lower()
    padding = str(row["driver"] == "gcc").lower()
    code = literal(bytes.fromhex(row["bytes"]))
    form, site = f"{key}_form", f"{key}_site"
    args = f"Library::{key}, {form}, {site}"
    entries = [
        f"    fn {form} → Form {{ Form::mk({windows}, {padding}, {row['relative']:#x}) }}",
        f"    fn {site} → Site {{ Site::mk({row['entry']:#x}, {row['address']:#x}, {code}) }}",
        f"    theorem {key}_match: Matched({form}, {site}) {{\n"
        f"        ⟨Refl(), Refl(), Code::decoded({form}.code(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())⟩\n    }}",
        f"    theorem {key}_wrapper: Certificate({args}) {{\n"
        f"        issue({args}, Library::{key}_proof, {key}_match)\n    }}",
    ]
    if exercise:
        handler = f"bv({row['handler']:#x}, 64)"
        entries.append(
            f"    theorem {key}_all: Example::Test({form}, {site}, {handler}) {{\n"
            f"        Example::exercise({args}, {handler}, {key}_wrapper,\n"
            f"            ⟨Refl(), Refl(), le_of_leb(Refl()), le_of_leb(Refl())⟩, le_of_leb(Refl()))\n    }}")
    return entries


def module(rows, out, machine):
    imports = ("import examples::c::resize::exercise;\nimport x86::Thread::Decoded;\nimport x86::Thread::Image;"
               if machine else "import examples::c::resize::verified;")
    body = [imports, "namespace C::Resize::Library {"]
    for row in rows:
        body += definitions(out, row)
    if machine:
        body.append("}\n\nnamespace C::Resize::Machine {")
        for row in rows:
            body += dispatch(row)
    return "\n\n".join(body) + "\n}\n"


def registration(rows, out):
    body = ["import examples::c::install::exercise;\nimport x86::Thread::Encoded;",
            module(rows, out, True), "namespace C::Install::Machine {"]
    for row in rows:
        body += certificate(tag(row), row, source(out, row, INSTALL), client_source(out / row["driver"], row))
    return "\n\n".join(body) + "\n}\n"


def restore(rows, out):
    body = ["import examples::c::errno::exercise;\nimport x86::Thread::Decoded;\nimport x86::Thread::Image;\n"
            "import x86::Thread::Ranges;",
            module(rows, out, False), "namespace C::Errno::Observed {"]
    for row in rows:
        body += free_certificate(tag(row), row)
    return "\n\n".join(body) + "\n}\n"


def prove(out, name, text):
    path = out / (name + ".hthr")
    wire = path.with_suffix(".k1")
    path.write_text(text)
    result = check(path, wire=wire, seconds=1200, arena_fuel=2_000_000_000)
    result.update(module_sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()))
    return result


def proof(folder, name, text, record):
    path = folder / (name + ".hthr")
    require(path.read_text() == text and sha256(path.read_bytes()) == record["module_sha256"],
            f"{name} inputs changed")
    require(sha256(path.with_suffix(".k1").read_bytes()) == record["wire_sha256"], f"{name} replay file changed")
    arena = record["arena"]
    require(record["declarations"] > 0 and arena["entries"] > 0 and
            not any([record["axioms"], arena["axioms"], arena["unfinished"], arena["dependent"]]),
            f"incomplete {name} proof")
    return arena["entries"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="original source directory")
    cli.add_argument("--build", required=True, type=Path, help="trusted libuv.py output with both compilers")
    cli.add_argument("--out", required=True, type=Path, help="new output directory")
    cli.add_argument("--windows", action="store_true", help="use MinGW-w64 and Wine")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows Clang")
    cli.add_argument("--prove", action="store_true", help="run Heather checks and arena replays")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    if opt.windows != bool(opt.sysroot) or opt.sysroot and not opt.sysroot.is_dir():
        cli.error("supply --sysroot DIR with --windows only")
    try:
        out = opt.out
        out.mkdir(parents=True)
        profile = "mingw" if opt.windows else "linux"
        rows = []
        for clang in (False, True):
            b = Build(argparse.Namespace(**{**vars(opt), "out": opt.build}), clang)
            row = run(b, out / b.name, profile)
            rows.append(row)
            print(tag(row), "16 registration cases and 20 resize trials passed, slot", hex(row["address"]), flush=True)
        result = {"rows": rows}
        if opt.prove:
            result["source"] = prove(out, "observed", module(rows, out, False))
            result["machine"] = prove(out, "dispatch", module(rows, out, True))
            result["registration"] = prove(out, "registration", registration(rows, out))
            result["restore"] = prove(out, "restore", restore(rows, out))
        (out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
