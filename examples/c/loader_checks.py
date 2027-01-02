#!/usr/bin/env python3
"""Exercise read.py --both on real expansions and on deliberately changed inputs."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import NAMES, check_headers, drivers, source
from field_checks import refuses
from k1 import HERE, ROOT, require
from read import sha256


def loaded(dest, unit, name, claim, *flags):
    args = [sys.executable, HERE / "read.py", unit, name, "--load", dest, "--both", *flags]
    if claim == "fold":
        args.remove("--both")  # Both fold commands request both checkers themselves.
    elif claim:
        args.extend(["--prove-as", claim])
    gcc = "--gcc-info" in flags
    env = {**os.environ, "CLANG": "no-clang-on-this-path"} if gcc else os.environ
    subprocess.run(args, env=env, check=True)
    info = json.loads((dest / "receipt.json").read_text())
    expanded = (dest / "expanded.i").read_bytes()
    check_headers(info, expanded)
    require(info["input_sha256"] == sha256(expanded) and info["source_sha256"] == sha256(unit.read_bytes()), info)
    require(info["status"] == ("contract checked" if claim else "import checked"), info)
    require(info["graph_sha256"] == sha256((dest / "loaded.hthr").read_bytes()), info)
    require(info["wire_sha256"] == sha256((dest / "loaded.k1").read_bytes()), info)
    proof = info["checked"]["proof"]
    require(proof["sha256"] == sha256((dest / "loaded" / "proof.k1").read_bytes()), info)
    require(proof["ref"]["entries"] == proof["arena"]["entries"] > 0, proof)
    for mode in ("ref", "arena"):
        require(not any(proof[mode][k] for k in ("axioms", "unfinished", "dependent")), proof)
    space = "C::Candidate" if gcc or claim else "C"
    roots = [f"{space}::Parsed::{key}" for key in [*info["dependencies"], name]]
    if claim:
        roots.append(f"{space}::verified")
        require(info["contract"]["name"] == claim, info)
    require(roots == proof["roots"] == info["obligations"], proof)
    for item in [info, *info["dependencies"].values()]:
        require(sha256(expanded[slice(*item["definition"])]) == item["definition_sha256"], item)
    return info


def database(folder, compiler, unit):
    cmd = [compiler, "-std=gnu17", "-O2", "-c", str(unit), "-o", unit.stem + ".o"]
    folder.mkdir()
    subprocess.run(cmd, cwd=folder, check=True)
    path = folder / "compile_commands.json"
    path.write_text(json.dumps([dict(arguments=cmd, directory=str(folder), file=str(unit))]))
    return "--database", path, "--gcc-info"


def exercise(tmp, cross):
    unit = tmp / "limits.c"
    (tmp / "words.h").write_text("""__extension__ typedef long unsigned int Word;
typedef Word Count;
#define BEFORE(x, y) ((x) < (y))
""")
    unit.write_text("""#include "words.h"
Count select_count(Count x, Count y) { return BEFORE(x,y) ? x : y; }
""")
    for target, bits in [("linux", 64), ("windows", 32)]:
        info = loaded(tmp / target, unit, "select_count", "minimum", "--target", target)
        require(info["result_bits"] == bits, info)
        require(f"::subject, {bits}," in info["contract"]["statement"], info)
    for i, (cc, target) in enumerate(drivers()[:2 if cross else 1]):
        flags = database(tmp / f"build{i}", cc, unit)
        info = loaded(tmp / f"gcc{i}", unit, "select_count", "minimum", *flags)
        width = 64 if target == "linux" else 32
        require("gcc_info" in info and "clang_version" not in info, info)
        require(f"::subject, {width}," in info["contract"]["statement"], info)
        for name in NAMES:
            program = source(name)
            flags = database(tmp / f"{name}-build{i}", cc, program)
            loaded(tmp / f"{name}-gcc{i}", program, name, name, *flags)
    for name in NAMES:
        for target in ("linux", "windows"):
            loaded(tmp / f"{name}-{target}", source(name), name, name, "--target", target)
    from fold_checks import exercise as folds
    from fold_query_checks import exercise as questions
    folds(tmp, cross)
    questions(tmp)
    client = tmp / "client.c"
    client.write_text("""typedef unsigned element;
static inline element load_at(const element *p, unsigned i) { return p[i]; }
static element increase(element i) { return i + 1; }
element forward(const element *p) {
    element v = load_at(p, 0);
    v = increase(v);
    return v;
}
""")
    caller = loaded(tmp / "caller", client, "forward", None)
    require(list(caller["dependencies"]) == ["load_at", "increase"], caller)

    # Change only the proposed type, leaving the selected bytes alone.
    text = (tmp / "linux" / "loaded.hthr").read_text()
    first = text.index("    fn Header::")
    prefix = text[:text.rindex("}", 0, first) + 1]
    wrong = prefix.replace("Typedef::Kind::ulong", "Typedef::Kind::ullong")
    require(wrong != prefix, "missing test typedef")
    refuses(tmp / "type.hthr", wrong, "line0", "wrong unsigned type", marker="c_type_words")

    # The definition still parses, but the comparison now computes maximum.
    changed = tmp / "wrong"
    unit.write_bytes(unit.read_bytes().replace(b"? x : y", b"? y : x"))
    failed = subprocess.run([sys.executable, HERE / "read.py", unit, "select_count", "--both",
                             "--prove-as", "minimum", "--load", changed], capture_output=True, text=True)
    require(failed.returncode == 1 and "Select::Correct" in failed.stderr, failed.stderr)
    info = json.loads((changed / "receipt.json").read_text())
    require(info["status"] == "unchecked" and "checked" not in info, info)
    print("Refused a different type of the same width and a reversed result.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mingw", action="store_true", help="also use the configured Windows GCC")
    parser.add_argument("--out", type=Path, help="preserve the builds and checked inputs in a fresh directory")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
        exercise(args.out.resolve(), args.mingw)
    else:
        with TemporaryDirectory(dir=ROOT / "target") as tmp:
            exercise(Path(tmp), args.mingw)
