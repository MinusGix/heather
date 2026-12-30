"""Prove the effects of three source edits and a jump to the adjacent callback."""

import argparse
import json
from pathlib import Path
import subprocess

from k1 import ROOT, check, require
from read import sha256, source_text
from resize import module, source, tag
from check import literal


def edits(folder, row):
    free = source(folder, row, "uv__free")
    caller = source(folder, row, "uv__reallocf")

    def replace(data, old, new):
        require(data.count(old) == 1, f"expected one change to {old!r}")
        return data.replace(old, new)

    restore = next(line for line in free.splitlines() if b" = saved_errno;" in line)
    return [
        source_text("forget", replace(free, restore, b"")),
        source_text("bypass", replace(caller, b"newptr = uv__realloc(", b"newptr = uv__allocator.local_realloc(")),
        source_text("unguarded", replace(caller, b"    if (size > 0)", b"")),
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
    path = out / "controls.hthr"
    path.write_text("\n\n".join(body))
    check(path, wire=out / "controls.k1", seconds=1200, arena_fuel=2_000_000_000)
    print("Proved three distinct source effects and the redirect to the next slot.", flush=True)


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
