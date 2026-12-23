#!/usr/bin/env python3
"""Translate the part of Rattle's x86 model that some definitions need.

    translate.py RATTLE_CHECKOUT OUTPUT_FOLDER X86.Decode.Decoder.decode ...

Writes one Heather file per upstream file, under the same path. Proofs come out
too if a root is one. In a file of proofs, a declaration without a translation is
left out and reported."""
import multiprocessing
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import heather
import proofs
from syntax import Unsupported


def call(module):
    return translated(module)


def main(checkout, out, *roots):
    commit = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    world = heather.World(os.path.join(checkout, "x86-model"))
    closure = heather.Closure(world, roots)
    # The long files first, so that no worker starts one at the end.
    modules = sorted(closure.need, key=lambda m: (-len(world.source(m).tokens), m))
    # Every file needs these, so they come before the workers split off.
    world.shared_type("")
    world.twins(heather.Emitter(world, closure, modules[0]))

    global translated
    def translated(module):
        kind = proofs.Prover if proofs.is_proof_module(module) else heather.Emitter
        emitter = kind(world, closure, module)
        try:
            text = emitter.file(commit)
        except Unsupported as e:
            return None, [f"{module}: {e}"]
        return text, emitter.missing

    bad = sum(print(f"by-hand/: {why}") is None for why in proofs.strays(world))
    with multiprocessing.get_context("fork").Pool() as pool:
        for module, (text, missing) in zip(modules, pool.imap(call, modules), strict=True):
            for why in missing:
                print(why)
            if text is None:
                bad += 1
                continue
            path = os.path.join(out, *module.split(".")[1:]) + ".hthr"
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(proofs.unmarked(text))
    if any(map(proofs.is_proof_module, modules)):
        with open(os.path.join(out, "Proofs", "Equality.hthr"), "w", encoding="utf-8") as f:
            f.write(proofs.unmarked(proofs.equality_file(world, closure, commit)))
    print(f"{sum(map(len, closure.need.values()))} definitions in {len(closure.need)} files, {bad} files refused")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
