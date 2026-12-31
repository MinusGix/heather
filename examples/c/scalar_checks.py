#!/usr/bin/env python3
"""Change one assumption at a time in the signed arithmetic and direct call examples."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, check, require, verify_replay
from scalar_link import load, site
from scalar_proof import proposal


def cases(out, units):
    original, wrapped = (deepcopy(units[f"Build{i}_0"]) for i in (0, 4))
    for u in (original, wrapped):
        u["functions"] = [f for f in u["functions"] if f["id"] == "has_successor"]
    a, b = original["functions"][0], wrapped["functions"][0]
    require("witnesses" in a and original["mode"] == "strict" and wrapped["mode"] == "wrap"
            and a["sha256"] == b["sha256"], "expected the edge.c pair")
    builds = [original, wrapped]
    text = proposal(builds, [(a, b)])
    path = out / "forward.hthr"
    path.write_text(text)
    check(path, seconds=600)
    message = "bv_decide: the goal can be false"
    refuses(out / "reverse.hthr", proposal(builds, [(b, a)]), "included", "x = 2147483647", marker=message)
    name = a["theorem"].removesuffix("::accepted")
    total = f"""namespace C::Object::Scalar::{name} {{
    theorem unsafe: Total(input, definition) {{
        Total::mk(parsed, λ x y => by bv_decide)
    }}
}}"""
    refuses(out / "total.hthr", text + "\n" + total, "unsafe", "x = 2147483647", marker=message)
    require("Binary::greater" in a["ast"], "expected >")
    fake = deepcopy(original)
    fake["functions"][0]["ast"] = a["ast"].replace("Binary::greater", "Binary::less")
    # Check the readback independently of the later execution proof.
    parsed = proposal([fake]).split("    theorem partial:", 1)[0] + "}\n}\n"
    refuses(out / "tree.hthr", parsed, "parsed")
    original["mode"] = "wrap"
    del a["witnesses"]
    refuses(out / "wrong_mode.hthr", proposal([original]), "run", "v.gpr.rdi = 2147483647", marker=message)
    return ["reverse", "total", "tree", "wrong_mode"]


def measurements(out, units, calls, source):
    data = json.loads((calls / "calls.json").read_bytes())
    verify_replay(calls, "calls", data["proof"])
    require(source == data["receipt_sha256"], "links from a different proof")
    s = data["images"][0]["sites"][0]
    unit = deepcopy(units[data["images"][0]["unit"]])
    fn, = (f for f in unit["functions"] if f["theorem"] == s["theorem"])
    unit["functions"] = [fn]
    prefix = "import examples::c::scalar::site;\n" + proposal([unit])
    s = dict(s, theorem=fn["theorem"])
    path = out / "site.hthr"
    path.write_text(prefix + "\n" + site(0, s))
    check(path, seconds=1200)
    wrong = dict(s, dest=s["dest"] + 1)
    refuses(out / "address.hthr", prefix + "\n" + site(0, wrong), "linked")
    # Keep the addresses, decoder inputs and text of the object fixed.
    body = bytearray.fromhex(s["body"])
    body[0] ^= 1
    wrong = dict(s, body=body.hex())
    refuses(out / "text.hthr", prefix + "\n" + site(0, wrong), "linked")
    return ["address", "text"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path, help="output of the edge.c comparison")
    cli.add_argument("--calls", type=Path, help="its scalar_clients.py output")
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    try:
        require(Path.cwd() == ROOT, "run from the Heather root")
        units, source = load(opt.folder)
        opt.out.mkdir(parents=True)
        names = cases(opt.out, units)
        if opt.calls:
            names.extend(measurements(opt.out, units, opt.calls, source))
        (opt.out / "checks.json").write_text(json.dumps(dict(refused=names)) + "\n")
        print("Rejected", ", ".join(names))
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
