#!/usr/bin/env python3
"""Translate the part of Rattle's x86 model that some definitions need.

    translate.py RATTLE_CHECKOUT OUTPUT_FOLDER X86.Decode.Decoder.decode ...

Writes one Heather file per upstream file, under the same path."""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import heather
from syntax import Unsupported


def main(checkout, out, *roots):
    commit = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    world = heather.World(os.path.join(checkout, "x86-model"))
    closure = heather.Closure(world, roots)
    bad = 0
    for module in sorted(closure.need):
        try:
            text = heather.Emitter(world, closure, module).file(commit)
        except Unsupported as e:
            print(f"{module}: {e}")
            bad += 1
            continue
        path = os.path.join(out, *module.split(".")[1:]) + ".hthr"
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
    print(f"{sum(map(len, closure.need.values()))} definitions in {len(closure.need)} files, {bad} files refused")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
