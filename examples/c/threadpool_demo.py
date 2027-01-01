#!/usr/bin/env python3
"""Follow a submitted request through the worker and both C event loops to application memory."""

import argparse
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import owner_source
from pool_source import match_pairs
import queue_callback
from queue_detach import prepare
import queue_evidence
import queue_jobs
from rapid import slice_proof
from read import sha256
import threadpool_inputs
import threadpool_source


DEMO = "C::Source::Links::Queue::Callback::Demo"
IMPORTS = """import self::callback;
import self::owner;
import self::library;
import self::post;
import examples::c::threadpool::install;
import std::core::bool;
"""


def library(build):
    """The event loop selects its routines from the worker's parsed library."""
    return f"""import examples::c::threadpool::install;
import self::post;
import std::core::option;
import std::core::bool;
namespace C::Source::Links::Queue::Observed {{
    fn input → Option<Library> {{ Worker::Observed::{build}::input.library() }}
    fn lib → Library {{ checked(input) }}
    fn api → Routines {{ checked(routines(lib)) }}
    theorem shape: lib.layout = Shape::mk(b"uv__queue", [b"next", b"prev"]) {{ by compute }}
    theorem opened: input = Some(lib) {{ checked_eq(input, Refl()) }}
    theorem selected: routines(lib) = Some(api) {{ checked_eq(routines(lib), Refl()) }}
    theorem method: Worker::Observed::{build}::input.routines() = Some(api) {{
        Worker::Observed::{build}::input.shared_api(opened, shape, Refl(), selected)
    }}
    theorem agree: Worker::Observed::{build}::api = api {{
        Option::some_inj(Worker::Observed::{build}::queue.symm.trans(method))
    }}
    theorem established: Verified(api) {{
        have h := Worker::Observed::{build}::helpers;
        rw(agree) in h;
        h
    }}
}}
"""


def sample(name, build, win):
    return f"""namespace C::Source::Links::Queue::Callback::Demo::MeasuredCase::{name} {{
    theorem shared: Worker::Verified(Worker::Observed::{build}::input, {win}, Queue::Observed::api) {{
        have v := Worker::Observed::{build}::verified;
        rw(Queue::Observed::agree) in v;
        v
    }}

    fn c → Checked({win}) {{
        assemble({win}, Submit::Observed::{build}::source, Worker::Observed::{build}::input,
            Queue::Observed::api, Posting::Observed::{build}::helpers,
            Submit::Observed::{build}::parsed, shared, Posting::Observed::{build}::parsed,
            Measured::{name}::src, Owner::Measured::site, Owner::Measured::{name}::measured,
            Owner::Measured::{name}::layout, Measured::{name}::part, Queue::Observed::lib,
            Measured::{name}::profile, Measured::{name}::inputs, Measured::{name}::study, Refl(), Refl())
    }}

    theorem clear: Receipt({win}, c, true) {{ c.run(true) }}
    theorem keep: Receipt({win}, c, false) {{ c.run(false) }}
}}
"""


def sources(key, item, result, pairs, job):
    require(key.startswith(("linux_", "windows_")), key)
    for k in ("node", *queue_evidence.METHODS):
        require(item["parts"][k] == result["text"][k], f"{key} different {k} definition")
    win = str(key.startswith("windows_")).lower()
    return dict(owner=owner_source.proposal(pairs),
                post=threadpool_source.propose({key: item}, include_edits=False),
                library=library(key),
                callback=queue_callback.propose({key: result}, pairs, {key: job}),
                demo=IMPORTS + "\n".join(sample(p["name"], key, win) for p in pairs))


def controls(folder, key, pairs):
    tests = {}
    for pair in pairs:
        n = pair["name"]
        a = f"Owner::Measured::{n}"
        b = f"Measured::{n}"
        w = f"Worker::Observed::{key}"
        tests.update({
            "other_platform_" + n: f"{a}::layout = path(Bool::not({w}::win))",
            "wrong_head_" + n: f"{b}::profile.head = Worker::mutex_offset({w}::win)",
            "wrong_prefix_" + n: f"{b}::src.original = {b}::src.replacement",
        })
    tests["reversed_slots"] = f"{w}::input.shared.values = [16, 8, 8, 0, 4, 4]"
    tests["different_method"] = f"{w}::input.methods.init = {w}::input.methods.remove"
    text = IMPORTS + "import std::data::list::list;\nnamespace " + DEMO + " {\n"
    for name, statement in tests.items():
        text += f"    theorem {name}: {statement} {{ Refl() }}\n"
    errors = refuses(folder / "negative.hthr", text + "}\n", list(tests))
    require(all("Refl()" in s for s in errors), errors)
    print("  rejected", len(tests), "wrong platform, method, layout and edit claims", flush=True)
    return list(tests)


def collect(args):
    stamp, results, pairs = queue_evidence.collect(args.queues, args.clients)
    args.out.mkdir()
    tmp = args.out / "jobs"
    tmp.mkdir()
    jobs = queue_jobs.extract(args.clients, results, tmp)
    items = threadpool_inputs.collect(args.clients, args.out / "work")
    builds = match_pairs(pairs, items)
    for p in pairs:
        require(builds[p["name"]] == queue_callback.key_for(p, jobs), "different threadpool inputs")
    return stamp, results, pairs, jobs, items, builds


def run(args):
    stamp, results, pairs, jobs, items, builds = collect(args)
    path = args.out / "receipt.json"
    report = dict(status="checking", experiment=stamp, pairs=builds, jobs=queue_callback.report(jobs),
                  inputs={k: v["report"] for k, v in items.items()}, proofs={})
    save(path, report)
    for key, item in items.items():
        group = [p for p in pairs if builds[p["name"]] == key]
        print(key, *(p["name"] for p in group), flush=True)
        modules = sources(key, item, results[key], group, jobs[key])
        folder = args.out / key
        imports = prepare(folder, modules, main="demo")
        proof = prove(folder, "demo", modules["demo"])
        claims = [f"{DEMO}::MeasuredCase::{p['name']}::{t}" for p in group for t in ("clear", "keep")]
        extra = controls(folder, key, group) if args.controls else []
        report["proofs"][key] = dict(proof=proof, imports=imports, theorems=claims, refused=extra)
        if args.replay and "replay" not in report:
            roots = [DEMO + "::Checked::run", DEMO + "::assemble", "C::Source::Worker::Input::shared_api"]
            report["replay"] = dict(build=key, **slice_proof(folder / "demo.hthr", folder / "demo.k1",
                                                             roots, allow_partial=False))
        save(path, report)

    require((stamp, results, pairs) == queue_evidence.collect(args.queues, args.clients), "changed inputs")
    for key, record in report["proofs"].items():
        folder = args.out / key
        verify_replay(folder, "demo", record["proof"])
        group = [p for p in pairs if builds[p["name"]] == key]
        for k, text in sources(key, items[key], results[key], group, jobs[key]).items():
            r = record["proof"] if k == "demo" else record["imports"][k]
            require(r["proposal_sha256"] == sha256(text.encode()) and r["sha256"] == digest(folder / (k + ".hthr")),
                    f"changed {key} {k}")
    if args.replay:
        r = report["replay"]
        require(r["sha256"] == digest(args.out / r["build"] / "demo/proof.k1"), "changed replay")
    report["status"] = "checked"
    save(path, report)
    print("Checked", len(pairs), "pairs with both callback choices. See", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--replay", action="store_true", help="also replay the common proof in both kernels")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.queues = args.queues.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
