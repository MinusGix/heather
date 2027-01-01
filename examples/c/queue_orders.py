#!/usr/bin/env python3
"""Reorder five real statements. Compile every edit and run only initialized orders."""

import argparse
from collections import Counter
from itertools import permutations
from math import perm
from pathlib import Path
import subprocess
from types import SimpleNamespace

from k1 import ROOT, require
from libuv import Build
from lift_libuv import digest, save
from queue_evidence import CLIENT, METHODS, collect
from queue_proof import common
from read import invoke, sha256


HARNESS = CLIENT.with_name("orders.inc")
STEPS = (b"n->next = h->next;", b"n->prev = h->prev;", b"uv__queue_init(h);",
         b"n->next->prev = n;", b"n->prev->next = n;")


def predict(order):
    """A proposal. Both positive and negative claims need a Heather proof."""
    first, last, clear, repair_first, repair_last = map(order.index, range(5))
    if first > repair_first or last > repair_last:
        return "early"
    if first > clear or last > clear:
        return "wrong"
    return "same"


def variants(raw):
    lines = raw.splitlines(keepends=True)
    positions = [i for i, line in enumerate(lines) if line.strip() in STEPS]
    require(len(positions) == 5 and tuple(lines[i].strip() for i in positions) == STEPS
            and positions == list(range(positions[0], positions[0] + 5)), "different move edit")
    out = {}
    for order in permutations(range(5)):
        key = "schedule_" + "".join(map(str, order))
        changed = lines.copy()
        for dst, source in zip(positions, order, strict=True):
            changed[dst] = lines[positions[source]]
        source = b"".join(changed).replace(b"void detach_first(", b"void " + key.encode() + b"(")
        out[key] = (source, predict(order))
    require(Counter(v for _, v in out.values()) == dict(same=16, early=90, wrong=14), "incomplete schedules")
    return out


def program(edits):
    source = CLIENT.read_bytes()
    includes = source[:source.index(b"void via_library(")]
    shared = source[source.index(b"enum { count = "):source.index(b"static void trial(")]
    shared = b"".join(s for s in shared.splitlines(True) if not s.startswith(b"static unsigned cases,"))
    body = b"\n\n".join(text for text, _ in edits.values())
    tests = "".join(f'  one("{k}", {k});\n' for k, (_, kind) in edits.items() if kind != "early")
    main = "int main(void) {\n" + tests + "  return 0;\n}\n"
    return b"\n".join([includes, body, shared, HARNESS.read_bytes(), main.encode()])


def validate_source(data, selected, edits):
    for k in ("node", *METHODS):
        require(data.count(selected[k]) == 1, f"changed helper {k}")
    for k, (text, _) in edits.items():
        require(data.count(text) == 1, f"different expanded function {k}")


def observations(edits, stdout):
    rows = {}
    for line in stdout.decode("ascii").splitlines():
        key, *values = line.split()
        require(key not in rows and key in edits, "unexpected schedule")
        kind = edits[key][1]
        require(kind != "early" and len(values) == 16, f"unexpected execution {key}")
        expected = [(perm(7, n), 0) if not n or kind == "same" else (0, perm(7, n)) for n in range(8)]
        row = [tuple(map(int, values[i:i+2])) for i in range(0, len(values), 2)]
        require(row == expected, f"unexpected ring counts {key} {row}")
        rows[key] = row
    require(set(rows) == {k for k, (_, kind) in edits.items() if kind != "early"}, "missing schedule run")
    return rows


def one(args, key, group, selected, edits):
    target, compiler = key.split("_")
    cfg = SimpleNamespace(out=args.out / target, libuv=args.libuv, windows=target == "windows", sysroot=args.sysroot)
    cc = Build(cfg, compiler == "clang")
    cc.dest.mkdir(parents=True)
    require(Path(cc.cc).resolve() == Path(group["commands"][0][0]).resolve(), "different compiler")
    src, expanded = cc.dest / "orders.c", cc.dest / "orders.i"
    obj, exe = cc.dest / ("orders" + cc.object), cc.path("orders")
    src.write_bytes(program(edits))
    flags = [cc.cc, *cc.flags, "-std=gnu11", "-O3", "-fno-strict-aliasing"]
    cc.run(*flags, "-I", cc.source / "include", "-I", cc.source / "src", "-E", src, "-o", expanded)
    validate_source(expanded.read_bytes(), selected, edits)
    cc.run(*flags, "-Wall", "-Wextra", "-Werror", "-x", "cpp-output", "-c", expanded, "-o", obj)
    cc.run(cc.cc, *cc.flags, obj, *cc.link, "-o", exe)
    response = invoke([*cc.runner, exe])
    rows = observations(edits, response)
    total = sum(sum(row) for counts in rows.values() for row in counts)
    print(key, len(edits), "compiled,", len(rows), "executed,", total, "comparisons", flush=True)
    return dict(source=digest(src), expanded=digest(expanded), object=digest(obj), image=digest(exe),
                commands=cc.commands, output=sha256(response), comparisons=total, observations=rows)


def run(args):
    stamp, results, _ = collect(args.inputs, args.clients)
    selected = common(results)
    edits = variants(selected["detach_first"])
    args.out.mkdir()
    path = args.out / "orders.json"
    record = dict(status="running", experiment=stamp, harness=digest(HARNESS), builds={},
                  variants={k: dict(sha256=sha256(text), prediction=kind) for k, (text, kind) in edits.items()})
    for key, data in results.items():
        record["builds"][key] = one(args, key, data["group"], selected, edits)
        save(path, record)
    record["status"] = "observed"
    save(path, record)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path)
    cli.add_argument("inputs", type=Path, help="queue_inputs.py output")
    cli.add_argument("clients", type=Path, help="owner_clients.py output")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--sysroot", type=Path, help="MinGW-w64 sysroot for Windows Clang")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.inputs = args.inputs.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run from the checkout root with a fresh output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
