#!/usr/bin/env python3
"""Check both complete uv__work_done paths through return for every linked build."""

import argparse
import json
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
import metrics_assembly as asm
import metrics_inputs
import metrics_source
from owner import prove
import queue_assembly
import queue_callback
import queue_dequeue
import queue_detach
import queue_jobs
from read import sha256


def conclusion(name):
    args, before, after, both = queue_dequeue.arguments(name)
    d = "Detach::Observed::" + name
    last = "Source::Metrics::Observed::" + name
    inputs = (f"{d}::sources, {d}::Before::version{before}, {d}::After::version{after}, "
              f"Before::loop, After::loop, {last}::input")
    return f"""import examples::c::metrics::client;
import self::detach;
import self::dequeue;
import self::metrics;
import self::tail;

namespace C::Object::Metrics::Observed::{name} {{
    theorem linked{args}: Linked({inputs}) {{
        Linked::mk(Dequeue::Observed::{name}::checked{both}, {last}::checked,
            Checked::mk(Before::path, Before::checked{before}, Before::restored{before}),
            Checked::mk(After::path, After::checked{after}, After::restored{after}))
    }}

    theorem callback{args}: Agreement({inputs}) {{
        linked{both}.agreement
    }}
}}
"""


def modules(pair, builds, jobs, items):
    name = pair["name"]
    key = metrics_source.check_inputs(pair, jobs, items)
    sources = queue_detach.modules(pair, builds, jobs)
    code = asm.IMPORTS + "\n".join(asm.module(row, name, side) for side, row in queue_dequeue.rows(pair).items())
    src = metrics_source.propose([pair], {name: key}, {key: items[key]})
    require(src.count("import self::owner;") == 1, "missing owner dependency")
    sources.update(paths=queue_dequeue.paths(pair), dequeue=queue_dequeue.conclusion(name),
                   metrics=src.replace("import self::owner;", "import self::registration;"), tail=code,
                   complete=conclusion(name))
    return sources


def controls(dest, pair):
    """Change a single instruction, claim or restore offset at a time."""
    name = pair["name"]
    block = [asm.IMPORTS, "import self::tail;", f"namespace C::Object::Metrics::Observed::{name} {{"]
    names = []

    def reject(key, claim, proof="Refl()"):
        names.append(key)
        block.append(f"    theorem {key}{claim} {{ {proof} }}")

    for side, row in queue_dequeue.rows(pair).items():
        p = asm.parts(row)
        group = [z for z in row["lines"] if p["update"] <= z["offset"] < p["empty"]]
        stack = [z for z in row["lines"] if p["empty"] <= z["offset"] <= p["ret"]]

        def wrong(key, z, old, new):
            expected = asm.normalize(z)
            require(expected and expected.count(old) == 1 and old != new, f"unrecognized {key}")
            changed = expected.replace(old, new)
            data = queue_assembly.literal(bytes.fromhex(z["bytes"]))
            reject(f"{key}_{side}", f": Lift::candidate({side}::features, {data}).get(Triv).instr = {changed}")

        require(group[0]["hint"] == group[2]["hint"], "expected the pointer to be loaded twice")
        guard, = (z for z in row["lines"] if p["exit"] < z["offset"] < p["update"])
        wrong("count", guard, "Cond::equal", "Cond::notEqual")
        wrong("store", group[1], ", 16)", ", 24)")
        op = "add" if queue_assembly.packed(row) else "sub"
        wrong("direction", group[1], "AluOp::" + op, "AluOp::" + ("add" if op == "sub" else "sub"))
        wrong("timeout", group[3], ", 192)", ", 196)")
        wrong("branch", group[-2], "Cond::notEqual", "Cond::equal")
        wrong("waiting", group[-1], ", 24)", ", 16)")
        amount = int(stack[0]["hint"].split("$")[1].split(",")[0], 0)
        wrong("reserve", stack[0], f", {amount})", f", {amount + 8})")
        wrong("register", stack[1], "Gpr::rbx", "Gpr::rbp")
        wrong("jump", stack[-1], "Asm::ret", "Asm::jmp(bv(8, 64))")
        repeat = group[2]
        require(repeat["hint"].startswith("mov"), "expected reload")
        offset = p["disp"]
        if offset < 0:
            wrong("reload", repeat, f"bv({-offset}, 64)", f"bv({-offset - 8}, 64)")
        else:
            wrong("reload", repeat, f", {offset})", f", {offset + 8})")
        f = side + "::frame"
        start = "(v: View, own: Rights, m: Bytewise, h: Work::Home(own, v, " + f + ".spills(v), m))"
        reject("early_" + side, start + ": Work::Pop(own, m, v.gpr.rsp - bv(8, 64), v.returnTo())",
               "by c_return(h)")
        reject("stale_" + side, start + ": Work::Pop(own, m, v.gpr.rsp - bv(8, 64), v.gpr.rbx)",
               "by c_pop(h)")
    block.append("}")
    refuses(dest / "negative.hthr", "\n".join(block) + "\n", names, "proves an equality only when",
            "pop is at the wrong stack offset", "stack pointer misses caller's return address", marker="c_return")
    print(f"  rejected {len(names)} changes to counters, reload, branch and return", flush=True)
    return names


def report(pair):
    links = queue_detach.report(pair)
    loop = queue_dequeue.summary(pair)
    paths = {}
    for side, row in queue_dequeue.rows(pair).items():
        p = asm.parts(row)
        body = [z for z in row["lines"] if p["exit"] <= z["offset"] <= p["ret"]]
        require(body[-1]["hint"] == "ret" and all(asm.normalize(z) for z in body), "unaccounted tail")
        paths[side] = dict(points=p, instructions=len(body), address=row["linked"]["address"] + p["ret"],
                           tail=sha256(bytes.fromhex("".join(z["bytes"] for z in body))))
    return dict(detach=links, loop=loop, paths=paths,
                theorem=f"C::Object::Metrics::Observed::{pair['name']}::callback")


def validate(path, stamp, builds, pairs, jobs, items):
    data = json.loads(path.read_bytes())
    require(data["inputs"] == stamp and data["jobs"] == queue_callback.report(jobs), "different source")
    require(data["metrics"] == {k: v["report"] for k, v in items.items()}, "different metrics probes")
    require(list(data["pairs"]) == [p["name"] for p in pairs], "different linked pairs")
    for pair in pairs:
        name = pair["name"]
        folder = path.parent / name
        record = data["pairs"][name]
        require(record["sites"] == report(pair), "different links or paths")
        sources = modules(pair, builds, jobs, items)
        require(set(record["imports"]) == set(sources) - {"complete"}, "different module list")
        for stem, text in sources.items():
            info = record["proof"] if stem == "complete" else record["imports"][stem]
            require(info["proposal_sha256"] == sha256(text.encode())
                    and info["sha256"] == digest(folder / (stem + ".hthr")), f"changed {name} {stem}")
        verify_replay(folder, "complete", record["proof"])
    return data


def run(args):
    stamp, builds, pairs = queue_detach.inputs(args.queues, args.clients, args.locks)
    args.out.mkdir()
    jobs = queue_jobs.extract(args.clients, builds, args.out)
    items = metrics_inputs.collect(args.clients, args.out)
    require(jobs.keys() == items.keys(), "different target matrix")
    path = args.out / "receipt.json"
    data = dict(status="checking", inputs=stamp, jobs=queue_callback.report(jobs),
                metrics={k: v["report"] for k, v in items.items()}, pairs={})
    save(path, data)
    for pair in pairs:
        name = pair["name"]
        print(name, flush=True)
        dest = args.out / name
        sources = modules(pair, builds, jobs, items)
        imports = queue_detach.prepare(dest, sources, main="complete")
        proof = prove(dest, "complete", sources["complete"])
        negative = controls(dest, pair) if args.controls else []
        data["pairs"][name] = dict(imports=imports, proof=proof, sites=report(pair), negative=negative)
        save(path, data)
    checked = validate(path, *queue_detach.inputs(args.queues, args.clients, args.locks), jobs, items)
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("locks", type=Path, help="trusted relay_inputs.py results from the same inventories")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--controls", action="store_true", help="require rejection of changed claims")
    args = cli.parse_args()
    for key in ("queues", "clients", "locks", "out"):
        setattr(args, key, getattr(args, key).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
