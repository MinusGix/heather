"""Check a user-supplied fold against actual definition bytes, including the loop controls."""

import json
import subprocess
import sys

from check import drivers, source
from compile_commands import Unsupported
from fold_proof import expression, literal
from k1 import HERE, require

SCORE = ("--fold", "7", "acc * 33 + x")


def syntax():
    require(expression("acc + x * 3", 8, 32) == expression("acc + (x * 3)", 8, 32), "precedence")
    require(expression("acc ^ x | 3", 8, 32) == expression("(acc ^ x) | 3", 8, 32), "bitwise")
    require(expression("acc - x - 3", 8, 32) == expression("(acc - x) - 3", 8, 32), "associativity")
    require(literal("0xff", 8) == literal("255", 8), "base")
    bad = ["", "()", "acc++", "acc x", "ix", "acc / x", ")", "(x", "x)", "acc + 1.0",
           "acc + 01", "0x", "-1", "256", "0x100", "x; theorem z", "{", "acc+" * 128 + "x"]
    for t in bad:
        try:
            expression(t, 8, 8)
        except Unsupported:
            continue
        raise AssertionError(t)


def refused(dest, unit, flags, marker):
    args = [sys.executable, HERE / "read.py", unit, "score", "--load", dest, *flags]
    failed = subprocess.run(args, capture_output=True, text=True)
    require(failed.returncode == 1 and marker in failed.stderr and
            "Could not prove fold." in failed.stderr, (dest, failed.stderr))
    info = json.loads((dest / "receipt.json").read_text())
    require(info["status"] == "unchecked" and "checked" not in info, info)


def exercise(tmp, cross):
    from loader_checks import loaded, database

    syntax()
    unit = HERE / "syntax/score.c"
    modes = [("--target", "linux"), ("--target", "windows")]
    for i, (cc, _) in enumerate(drivers()[:2 if cross else 1]):
        modes.append(database(tmp / f"score-build{i}", cc, unit))
    for i, flags in enumerate(modes):
        info = loaded(tmp / f"score{i}", unit, "score", "fold", *SCORE, *flags)
        c = info["contract"]
        require((c["seed"], c["step"]) == SCORE[1:], c)
        require((c["element_bits"], c["accumulator_bits"]) == (8, 32), c)
        if "--gcc-info" in flags:
            require("gcc_info" in info and "clang_version" not in info, info)
            require(info["result_bits"] == c["accumulator_bits"], info)
        auto = loaded(tmp / f"auto{i}", unit, "score", "fold", "--infer-fold", *flags)
        require(auto["contract"] == dict(c, inferred=True), auto["contract"])
        for p in ["loaded.hthr", "loaded.k1", "loaded/proof.k1"]:
            require((tmp / f"score{i}" / p).read_bytes() == (tmp / f"auto{i}" / p).read_bytes(), p)
    for name, bits in [("checksum", 32), ("sum", 64)]:
        info = loaded(tmp / f"{name}-fold", source(name), name, "fold", "--infer-fold")
        c = info["contract"]
        require((c["element_bits"], c["accumulator_bits"]) == (32, bits), c)
        require((c["seed"], c["step"]) == ("0", "acc + x"), c)
    info = loaded(tmp / "fnv1a-fold", source("fnv1a"), "fnv1a", "fold", "--infer-fold")
    require(info["contract"]["step"] == "(acc ^ x) * 0x100000001b3", info["contract"])
    refused(tmp / "seed", unit, ("--fold", "8", SCORE[2]), "initialize the accumulator")
    loaded(tmp / "rearranged", unit, "score", "fold", "--fold", "7", "32 * acc + (x + acc)")
    refused(tmp / "formula", unit, ("--fold", "7", "(acc + x) * 33"), "ring failed")
    for name, before, after, reason in [
        ("test", "j < count", "j <= count", "index is below the length"),
        ("stride", "j++", "j += 2", "increment the index by one"),
        ("return", "return value;", "return value + 1;", "return the accumulator"),
    ]:
        changed = tmp / f"{name}.c"
        src = unit.read_text()
        require(src.count(before) == 1, before)
        changed.write_text(src.replace(before, after))
        refused(tmp / name, changed, ("--infer-fold",), reason)
    print("Refused a changed seed, calculation, loop guard, stride and return value.")
