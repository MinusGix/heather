"""Check edited C definitions and changed instructions against the libuv experiment."""

import argparse
import json
from pathlib import Path
import subprocess

from k1 import ROOT, require
from read import sha256, source_text
from registration import client_source, placement, site
from resize import module, prove, registration, source, tag
from resize_build import INSTALL
from check import literal


def replace(data, old, new):
    require(data.count(old) == 1, f"expected one change to {old!r}")
    return data.replace(old, new)


def edits(folder, row):
    free = source(folder, row, "uv__free")
    caller = source(folder, row, "uv__reallocf")

    restore = next(line for line in free.splitlines() if b" = saved_errno;" in line)
    return [
        source_text("forget", replace(free, restore, b"")),
        source_text("bypass", replace(caller, b"newptr = uv__realloc(", b"newptr = uv__allocator.local_realloc(")),
        source_text("unguarded", replace(caller, b"    if (size > 0)", b"")),
    ]


def setter_edits(folder, row):
    key = tag(row)
    original = source(folder, row, INSTALL)
    client = client_source(folder / row["driver"], row)
    guard = replace(original, b" || free_func == ((void*)0)", b"")
    store = replace(original, b"uv__allocator.local_free = free_func;", b"")
    wrong = replace(original, b".local_free = free_func;", b".local_free = malloc_func;")
    changed = replace(client, b"calloc(1, n)", b"calloc(1, 1)")
    args = ", ".join("Expanded::" + name for name in (key, "guard", "store", "wrong", key + "_client", "changed"))
    # Change one shuffle control byte, retaining the real displacement
    # and every byte in both the failure and update paths.
    s = row["setter"]
    code = replace(bytes.fromhex(s["bytes"]), bytes.fromhex("0fc6c2dd"), bytes.fromhex("0fc6c288"))
    linked = site(s["entry"], row["address"], code.hex())
    return [
        "import examples::c::install::changes;\nimport x86::Thread::View::{ View };",
        registration([row], folder), "namespace C::Install::Machine {",
        source_text("guard", guard), source_text("store", store),
        source_text("wrong", wrong), source_text("changed", changed),
        f"    theorem effects: Control::Effects({args}) {{\n"
        f"        Control::compare({args}, {key}_proof.parsed, Refl(), Refl(), Refl(), {key}_client.parsed, Refl())\n    }}",
        "    fn edited(address: Linear) → Example::Load {\n"
        f"        let setter := {key}_site with {{ linked = {linked} }};\n"
        f"        let pair := {key}_pair with {{ site = setter }};\n"
        f"        Example::Load::mk(pair, {key}_link, address)\n    }}",
        "    theorem changed_result(address: Linear, seed: View, old: Raw):\n"
        f"        Control::mismatch(Expanded::{key}, edited(address), seed, old) {{\n"
        f"        Control::witness(Expanded::{key}, {key}_proof.parsed, edited(address),\n"
        f"            {placement()}, Refl(), Code::encoded(features, {key}.packed(0x88), Refl()), Refl(), seed, old)\n    }}",
        "}\n",
    ]


def controls(folder, out):
    out.mkdir(parents=True)
    result = json.loads((folder / "receipt.json").read_bytes())
    row, = [r for r in result["rows"] if r["driver"] == "clang"]
    original = module(result["rows"], folder, True)
    require(sha256(original.encode()) == result["machine"]["module_sha256"], "unrecognized proof input")

    # Leave the original load in the module. Parse each changed
    # definition successfully and prove the difference in its effects.
    key = tag(row)
    args = f"{key}, Expanded::forget, Expanded::bypass, Expanded::unguarded"
    body = ["import examples::c::resize::controls;\nimport examples::c::resize::offset;",
            module([row], folder, True), "namespace C::Resize::Library {",
            *edits(folder, row), f"    theorem compared: Changes::Checked({args}) {{\n"
            f"        Changes::check({args}, {key}_proof, ⟨Refl(), Refl(), Refl()⟩)\n    }}", "}"]

    # The changed instruction decodes, and a match succeeds at the
    # adjacent slot. A match at the original address is impossible.
    code = bytearray.fromhex(row["bytes"])
    win = row["profile"] == "mingw"
    offset = 8 if win else 7
    displacement = row["relative"] + 8
    code[offset:offset + 4] = displacement.to_bytes(4, "little")
    body += [
        "namespace C::Resize::Machine {",
        f"    fn trial → Form {{ Form::mk({str(win).lower()}, false, {displacement:#x}) }}",
        f"    fn changed → Site {{ Site::mk({row['entry']:#x}, {row['address']:#x}, {literal(code)}) }}",
        "    theorem mismatch: Redirected(trial, changed) {\n"
        "        reject(trial, changed, ⟨Refl(), Refl(),\n"
        "            Code::decoded(trial.code(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())⟩, Refl())\n    }", "}\n",
    ]
    proofs = {"resize": prove(out, "controls", "\n\n".join(body))}
    print("Proved three distinct source effects and the redirect to the next slot.", flush=True)
    whole = registration(result["rows"], folder)
    require(sha256(whole.encode()) == result["registration"]["module_sha256"], "unrecognized registration input")
    proofs["registration"] = prove(out, "changes", "\n\n".join(setter_edits(folder, row)))
    (out / "receipt.json").write_text(json.dumps(proofs, indent=2) + "\n")
    print("Checked three registration edits, changed calloc arguments and the one-byte shuffle edit.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="fresh resize.py --prove output")
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        controls(opt.folder, opt.out)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
