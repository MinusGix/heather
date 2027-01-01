#!/usr/bin/env python3
"""Check both complete work loops with their actual local uv_queue_work handlers."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
import metrics_inputs
import notify_inputs
from local_links import SIDES, report as local_report
from notify_links import completion
from owner_clients import load
from owner import prove
import queue_callback
import queue_completions
import queue_dequeue
import queue_detach
import queue_jobs
import queue_metrics
import queue_metrics_clients
from read import sha256


IMPORTS = """import examples::c::notify::client;
import examples::c::tactic::same_section;
import self::registration;
import self::detach;
import self::metrics;
import self::tail;
import self::notify;
import self::linked;
import self::frame;
"""


def conclusion(name, build):
    args, left, right, both = queue_dequeue.arguments(name)
    d = "Detach::Observed::" + name
    m = "Metrics::Observed::" + name
    x = "Source::Notify::Observed::" + build + "::source"
    inputs = (f"{d}::sources, {d}::Before::version{left}, {d}::After::version{right},\n"
              f"        {m}::Before::loop, {m}::After::loop, Source::Metrics::Observed::{name}::input,\n"
              f"        {x}, Before::body, After::body")
    links = []
    for side in SIDES:
        outer = f"Work::Observed::{name}::{side}::instance.route.body"
        links.append(f"""
    namespace {side} {{
        theorem handler: Linked({x}, {outer}, body) {{
            Linked::mk(verified, by c_same_section)
        }}

        theorem entry: body.r.pc = {outer}.r.text + bv(body.r.start, 64) {{ handler.entry }}
    }}""")
    return IMPORTS + f"""
namespace C::Object::Notify::Observed::{name} {{
{''.join(links)}

    theorem combined{args}: Pair({inputs}) {{
        Pair::mk({m}::framed{both}, Before::handler, After::handler, Refl())
    }}

    theorem callback{args}: Agreement({inputs}) {{
        combined{both}.agreement
    }}
}}
"""


def modules(pair, builds, jobs, metrics, handlers):
    name = pair["name"]
    key = queue_callback.key_for(pair, jobs)
    sources = queue_metrics.modules(pair, builds, jobs, metrics)
    more = completion.modules(name, key, handlers[key], completion.select(pair))
    require(sources.keys().isdisjoint(more), "ambiguous module")
    return dict(**sources, **more, frame=queue_metrics_clients.claims(name), combined=conclusion(name, key))


def controls(folder, name):
    """Both symbols can pass decode while disagreeing on the object or its layout."""
    parts = [IMPORTS, f"namespace C::Object::Notify::Observed::{name} {{"]
    names = []
    for side in SIDES:
        outer = f"Work::Observed::{name}::{side}::body"
        other = "After" if side == "Before" else "Before"
        for k, claim in [
            ("foreign", f"{other}::body with {{ r = {side}::body.r }}"),
            ("section", f"{side}::body with {{ r = {side}::body.r with {{ section = {side}::body.r.section + 1 }} }}"),
            ("moved", f"{side}::body with {{ r = {side}::body.r with {{ text = {side}::body.r.text + bv(1, 64) }} }}"),
        ]:
            bad = f"bad_{side}_{k}"
            names.append(bad)
            parts.append(f"""
    fn edit_{bad} → Reloc::Body {{ {claim} }}
    theorem {bad}: Reloc::SameSection({outer}, edit_{bad}) {{ by c_same_section }}""")
    parts.append("}")
    refuses(folder / "negative.hthr", "\n".join(parts) + "\n", names,
            "symbols are from different objects", "symbols belong to different sections",
            "inconsistent placement of this section", marker="c_same_section")
    print("  rejected", len(names), "changes to object and section identity", flush=True)
    return names


def runtime(folder, clients, pair, rows):
    """Re-read the local symbol in the separate execution harness. No PC equality assumed."""
    if folder is None:
        return {}
    data = json.loads((folder / "observed.json").read_bytes())
    require(data["status"] == "observed" and data["clients"] == clients
            and data["source"] == digest(queue_completions.CLIENT), "different execution inputs")
    platform, host, compiler = [x.lower() for x in re.findall("[A-Z][a-z]+", pair["name"])]
    directory = folder / platform / host
    samples = data["hosts"][platform + "_" + host]["links"]
    results = {}
    for side, v in SIDES.items():
        name = compiler + "-" + v
        sample = samples[name]
        image = directory / (name + (".exe" if platform == "windows" else ""))
        mapping = directory / (name + ".map")
        pool = Path(pair["programs"][v]["pool"]["file"])
        row = load(pool, "uv__queue_done", image, mapping)
        site = sample["sites"]["uv__queue_done"]
        require(sample["pool"] == row["object_sha256"] == rows[side]["object_sha256"]
                and sample["image"] == row["linked"]["sha256"]
                and sample["mapping"] == row["linked"]["map_sha256"]
                and site["address"] == row["linked"]["address"]
                and site["body"] == row["bytes_sha256"] == rows[side]["bytes_sha256"]
                and row["linked"]["bytes"] == rows[side]["linked"]["bytes"],
                "different completion in execution image")
        results[side] = dict(image=sample["image"], mapping=sample["mapping"], **site)
    return results


def report(pair, executions, clients):
    rows = completion.select(pair)
    return dict(work=queue_metrics.report(pair), handler=local_report(rows),
                runtime=runtime(executions, clients, pair, rows))


def validate(path, executions, stamp, builds, pairs, jobs, metrics, handlers):
    data = json.loads(path.read_bytes())
    require(data["inputs"] == stamp and data["jobs"] == queue_callback.report(jobs), "different source")
    for key, group in [("metrics", metrics), ("handlers", handlers)]:
        require(data[key] == {k: v["report"] for k, v in group.items()}, f"different {key} probes")
    require(list(data["pairs"]) == [p["name"] for p in pairs], "different links")
    for pair in pairs:
        name = pair["name"]
        dest = path.parent / name
        item = data["pairs"][name]
        require(item["sites"] == report(pair, executions, stamp["clients"]), "different objects or placements")
        sources = modules(pair, builds, jobs, metrics, handlers)
        require(set(item["imports"]) == set(sources) - {"combined"}, "different module list")
        for key, src in sources.items():
            proof = item["proof"] if key == "combined" else item["imports"][key]
            require(proof["proposal_sha256"] == sha256(src.encode())
                    and proof["sha256"] == digest(dest / (key + ".hthr")), f"changed {name} {key}")
        verify_replay(dest, "combined", item["proof"])
    return data


def run(args):
    stamp, builds, pairs = queue_detach.inputs(args.queues, args.clients, args.locks)
    args.out.mkdir()
    jobs = queue_jobs.extract(args.clients, builds, args.out)
    metrics = metrics_inputs.collect(args.clients, args.out)
    handlers = notify_inputs.collect(args.clients, args.out / "handlers")
    require(jobs.keys() == metrics.keys() == handlers.keys(), "different target matrix")
    path = args.out / "receipt.json"
    data = dict(status="checking", inputs=stamp, jobs=queue_callback.report(jobs),
                metrics={k: v["report"] for k, v in metrics.items()},
                handlers={k: v["report"] for k, v in handlers.items()}, pairs={})
    save(path, data)
    for pair in pairs:
        name = pair["name"]
        print(name, flush=True)
        dest = args.out / name
        sites = report(pair, args.executions, stamp["clients"])
        sources = modules(pair, builds, jobs, metrics, handlers)
        imports = queue_detach.prepare(dest, sources, main="combined")
        proof = prove(dest, "combined", sources["combined"])
        negative = controls(dest, name) if args.controls else []
        data["pairs"][name] = dict(imports=imports, proof=proof, sites=sites, negative=negative)
        save(path, data)
    checked = validate(path, args.executions, *queue_detach.inputs(args.queues, args.clients, args.locks),
                       jobs, metrics, handlers)
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("locks", type=Path, help="matching relay_inputs.py results")
    cli.add_argument("--executions", type=Path, help="also compare the queue_completions.py runtime links")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    args = cli.parse_args()
    for key in ("queues", "clients", "locks", "executions", "out"):
        if getattr(args, key):
            setattr(args, key, getattr(args, key).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
