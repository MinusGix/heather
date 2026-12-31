#!/usr/bin/env python3
"""Compare both Clight calls on exactly the source slices read by Heather."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from error_edit import AFTER, BEFORE, NAME, digest, verify
from k1 import ROOT, require
from read import sha256
from rocq.check import HERE, mappings


def inputs(directory, out):
    receipt = directory / "receipt.json"
    data = receipt.read_bytes()
    r = json.loads(data)
    verify(directory, r)
    slices = {}
    for u in r["units"]:
        f, = u["functions"]
        require(f["id"] == NAME, "wrong symbol")
        a, b = f["spans"]["body"]
        body = Path(u["expansion"]).read_bytes()[a:b]
        require(sha256(body) == f["sha256"]["body"], "different expanded input")
        group = "original" if u["group"] == "original" else "edited"
        require(slices.setdefault(group, body) == body, "compilers selected different text")
    old = slices["original"]
    require(len(r["units"]) == 6 and old.count(BEFORE) == 1 and old.replace(BEFORE, AFTER) == slices["edited"],
            "different source edit")
    require(data == receipt.read_bytes(), "receipt changed")
    for name, body in slices.items():
        (out / (name + ".c")).write_bytes(body + b"\n")
    return dict(receipt_sha256=sha256(data), inputs={k: sha256(s) for k, s in slices.items()})


def interpret(out, name):
    path = out / (name + ".c")
    body = path.read_bytes()
    minimum = "(-2147483647 - 1)"
    results = []
    for x in (minimum, "-2147483647", "0", "2147483647"):
        expected = "0" if x == "0" else minimum if x == minimum else "-2147483647"
        file = f"{name}_{len(results)}.c"
        test = f"int main(void) {{ return {NAME}({x}) == {expected}; }}\n"
        (out / file).write_bytes(body + test.encode())
        cmd = [os.environ.get("CERBERUS", "cerberus"), "--std=c11", "--batch", "--exec",
               "--mode=exhaustive", file]
        run = subprocess.run(cmd, text=True, capture_output=True, timeout=120, cwd=out)
        output = run.stdout + run.stderr
        bad = x == minimum and name == "edited"
        if bad:
            # The diagnostic must name the inner negation in the selected source.
            k = body.index(b"-sys_errno")
            line = body[:k].count(b"\n") + 1
            start = k - body.rfind(b"\n", 0, k)  # One-based column
            pos = f"<{line}:{start}--{line}:{start + len(b'-sys_errno')}>"
            require(run.returncode == 1 and 'Undefined {ub: "UB036_exceptional_condition"' in output
                    and pos in output, output)
        else:
            require(run.returncode == 0 and 'Defined {value: "Specified(1)"' in output, output)
        print("Cerberus", name, x, output.splitlines()[0], flush=True)
        results.append(dict(argument=x, command=cmd, output=output))
    return results


def run(opt):
    require(Path.cwd() == ROOT, "run in the Heather checkout")
    cc = opt.compcert.resolve()
    load = mappings(cc)
    out = opt.out.resolve()
    out.mkdir(parents=True)
    report = inputs(opt.edit, out)
    report["clightgen"] = subprocess.check_output([cc / "clightgen", "-version"], text=True).strip()
    report["exports"] = {}
    for name in ("original", "edited"):
        src, export = name + ".c", name + ".v"
        cmd = [cc / "clightgen", "-std=c18", "-normalize", "-o", export, src]
        subprocess.run(cmd, check=True, cwd=out)
        subprocess.run(["coqc", *load, export], check=True, cwd=out)
        record = dict(command=list(map(str, cmd)), sha256=digest(out / export))
        report["exports"][name] = record
        if opt.cerberus:
            record["cerberus"] = interpret(out, name)
    shutil.copyfile(HERE / "Translate.v", out / "Translate.v")
    subprocess.run(["coqc", *load, "Translate.v"], check=True, cwd=out)
    (out / "Evidence.v").write_text("Require Import Translate.\nPrint Assumptions both.\n"
                                    "Print Assumptions intermediate.\n")
    assumptions = subprocess.check_output(["coqc", *load, "Evidence.v"], text=True, cwd=out)
    print(assumptions, flush=True)
    report.update(assumptions=assumptions, proof_sha256=digest(out / "Translate.v"), coqchk=opt.coqchk)
    if opt.coqchk:
        subprocess.run(["coqchk", "-silent", *load, "Translate"], check=True, cwd=out)
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Checked the two Clight exports for all 32-bit arguments and any memory", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("compcert", type=Path, help="CompCert x86_64-linux tree built with -clightgen")
    cli.add_argument("edit", type=Path, help="output directory from error_edit.py with its inputs still available")
    cli.add_argument("--cerberus", action="store_true", help="also interpret four inputs to each expression")
    cli.add_argument("--coqchk", action="store_true", help="recheck compiled Rocq proofs and dependencies")
    cli.add_argument("--out", required=True, type=Path)
    try:
        run(cli.parse_args())
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
