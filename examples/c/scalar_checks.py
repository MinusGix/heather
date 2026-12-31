#!/usr/bin/env python3
"""Change one assumption at a time in the signed arithmetic and direct call examples."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

from field_checks import refuses
from k1 import HERE, ROOT, check, require, verify_replay
from scalar_link import load, site
from scalar_proof import proposal


def check_declarations():
    """Keep types at their declaration sites, even without a Clang tree."""
    from compile_commands import Unsupported
    from scalar_source import intervals

    body = b"Count f(Count x, Word y) { return x - y; }"
    base = b"typedef unsigned int Word;"
    alias = b"typedef Word Count;"
    local = b'void g(void) { const char *s = "}";\ntypedef int Word;\n}\n'

    def parts(prefix):
        data = prefix + body + b"\ntypedef Word Count;\n"
        spans = intervals(data, (len(prefix), len(prefix) + len(body)), "f")
        return [data[slice(*pair)] for pair in spans.values()]

    require(parts(local + base + b" " + alias + b"\n") == [base, alias, body], "alias chain or scope")
    for prefix in (local + alias, alias + base, base + base + alias,
                   base + alias + b"\nstatic\n", b"typedef long Word;" + alias):
        try:
            parts(prefix)
        except Unsupported:
            continue
        raise RuntimeError(f"invalid declaration selection after {prefix!r}")


def source_checks(out):
    """Exercise import, inclusion, checked refutation and inconclusive results separately."""
    check_declarations()
    out.mkdir()
    edge = HERE / "scalar" / "edge.c"
    maximum = out / "maximum.c"
    maximum.write_text(edge.read_text().replace("x < y ? x : y", "x > y ? x : y"))
    limit = "2147483647"

    def run(script, *args, failure=None):
        r = subprocess.run([sys.executable, HERE / script, *args], capture_output=True, text=True)
        require(r.returncode == (1 if failure else 0) and (not failure or failure in r.stderr), (r.stdout, r.stderr))

    def read(tag, path, fn, *flags, failure=None):
        folder = out / tag
        run("read.py", path, fn, *flags, "--load", folder, failure=failure)
        r = json.loads((folder / "receipt.json").read_bytes())
        kind = "contract checked" if "--prove-as" in flags else "import checked"
        require(r["mode"] == "scalar" and r["status"] == ("unchecked" if failure else kind), r)
        require(r["overflow"] == ("wrap" if "--wrap" in flags else "strict"), r)
        if not failure:
            verify_replay(folder, "loaded", dict(r["checked"], certificate_sha256=r["graph_sha256"],
                                                  wire_sha256=r["wire_sha256"]))
        return folder

    ordinary = read("ordinary", edge, "has_successor", "--scalar")
    wrapped = read("wrapped", edge, "has_successor", "--prove-as", "defined", "--wrap")
    read("partial", edge, "has_successor", "--prove-as", "defined", failure="Could not prove defined")
    lesser = read("lesser", edge, "lesser")  # Automatic reader selection
    signed = out / "signed.c"
    signed.write_text("int signed_result(void) { return 1; }\n")
    read("signed", signed, "signed_result")
    larger = read("larger", maximum, "lesser", "--scalar")

    def compare(tag, left, right, *flags, refuted=None, unchecked=False):
        folder = out / tag
        error = ("Exactness refuted" if refuted == "excluded agreement" else "Replacement refuted"
                 if refuted else "Could not establish" if unchecked else None)
        run("compare.py", left, right, "--rule", "scalar", "--out", folder, *flags, failure=error)
        r = json.loads((folder / "receipt.json").read_bytes())
        if refuted:
            require(r["status"] == "refuted" and r["reason"] == refuted, r)
            verify_replay(folder, "counterexample", r["counterexample"])
            if refuted == "undefined":
                require(r["arguments"] == [int(limit), 0], r)
        elif unchecked:
            require(r["status"] == "unchecked" and "checked" not in r and "counterexample" not in r, r)
        else:
            require(r["status"] == "checked" and ("contract" in r) == ("--prove-as" in flags), r)
            verify_replay(folder, "comparison", r["checked"])
        if "--when" in flags:
            require(r["condition"]["exact"] == ("--exact" in flags), r)
        return r

    compare("forward", ordinary, wrapped)
    compare("reverse", wrapped, ordinary, refuted="undefined")
    compare("different", lesser, larger, refuted="different result")
    compare("total", wrapped, wrapped, "--prove-as", "defined")
    compare("too_strong", ordinary, wrapped, "--prove-as", "defined", unchecked=True)
    compare("bad_example", ordinary, wrapped, "--defined-at", limit, "0", unchecked=True)
    root = HERE / "scalar"
    initial = read("index", root / "index.c", "in_range", "--scalar")
    short = read("shorter", root / "shorter.c", "in_range", "--scalar")
    small, larger_bound, agreement = (read(n, root / "limits.c", n, "--scalar")
                                      for n in ("small", "one_more", "agreement"))
    compare("bound", initial, short, "--when", small)
    compare("sharp", initial, short, "--when", agreement, "--exact")
    compare("not_exact", initial, short, "--when", small, "--exact", refuted="excluded agreement")
    big = compare("length", initial, short, "--when", larger_bound, refuted="different result")
    require(big["arguments"] == [2 ** 31, 2 ** 31 + 1], big)
    compare("not_admitted", initial, short, "--when", small, "--defined-at", "0", "4294967295", unchecked=True)
    compare("wrong_type", initial, short, "--when", lesser, unchecked=True)
    compare("partial_predicate", ordinary, wrapped, "--when", ordinary, unchecked=True)
    stale = out / "stale"
    stale.mkdir()
    for file in ("expanded.i", "loaded.hthr", "loaded.k1", "receipt.json"):
        (stale / file).write_bytes((lesser / file).read_bytes() + (b"\n" if file == "expanded.i" else b""))
    run("compare.py", stale, larger, "--rule", "scalar", "--out", out / "refused",
        failure="differs from the recorded input")
    require(not (out / "refused").exists(), stale)
    print("Checked scalar inclusions and refutations, refused a stale snapshot and unsupported claims", flush=True)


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
