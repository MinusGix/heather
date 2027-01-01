#!/usr/bin/env python3
"""Read both complete versions of uv__work_done and check the nested metrics layout."""

import argparse
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import save
import metrics_inputs
from owner import prove
import owner_source
import queue_callback
from queue_evidence import collect
from queue_jobs import extract
import queue_proof
from read import sha256, source_text


INTRO = """import examples::c::metrics::layout;
import self::callback;
import self::owner;
import std::core::option;
import std::data::list::list;

namespace C::Source::Metrics::Observed {
"""

CALL = "Links::Queue::Callback::Measured::"
SITE = "Owner::Measured::site"
HEADER = ("slot", "uv_metrics_alias", "uv_metrics", "uv__loop_metrics_alias",
          "uv__loop_metrics", "uv__loop_internal_fields_alias", "uv__loop_internal_fields")


def check_inputs(pair, jobs, items):
    key = queue_callback.key_for(pair, jobs)
    item = items[key]
    rest = item["loop"]
    job = jobs[key]
    require(rest == job["parts"]["rest"], "different callback loop")
    for i, (version, prefix) in enumerate([("original", "prefix"), ("changed", "replacement")]):
        r = item["report"][version]
        a, b = r["prefix"]
        require(r["object"] == job["objects"][i]
                and r["preceding"] == [b, b + len(rest)] and r["spans"]["suffix"][0] == b + len(rest)
                and b == a + len(job[prefix])
                and r["function"] == sha256(job[prefix] + rest + item["parts"]["suffix"]),
                "incomplete callback definition")
    return key


def inputs(key, item):
    parts = item["parts"]
    fields = ", ".join("Expanded::" + key + "_" + k for k in HEADER)
    target = "true" if key.startswith("linux_") else "false"
    layout = item["report"]["layout"]
    values = [layout[k] for k in metrics_inputs.KEYS]
    return "\n".join(source_text(key + "_" + k, parts[k]) for k in (*HEADER, "suffix")) + f"""
    fn {key} → Input {{
        Input::mk(Header::mk({fields}), Expanded::{key}_suffix, {values}, {target})
    }}
"""


def statement(name, key):
    ns = CALL + name
    layout = "Owner::Measured::" + name + "::layout"
    return f"""
    namespace {name} {{
        fn input → Input {{ {key} }}
        theorem checked:Verified({ns}::src,{SITE},{layout},{ns}::part,input) {{
            Verified::mk(Refl(), Refl(), le_of_leb(Refl()), Refl(), Refl())
        }}
    }}
"""


def propose(pairs, builds, items):
    parts = [INTRO] + [inputs(k, v) for k, v in items.items() if k in builds.values()]
    for p in pairs:
        parts.append(statement(p["name"], builds[p["name"]]))
    return "\n".join(parts) + "}\n"


def completed(pairs):
    parts = ["""import examples::c::metrics::complete;
import self::metrics;
import self::owner;
import self::callback;
import self::library;
import std::core::option;
import std::data::list::list;

namespace C::Source::Links::Queue::Callback::Measured {
"""]
    for pair in pairs:
        name = pair["name"]
        layout = "Owner::Measured::" + name + "::layout"
        end = "Metrics::Observed::" + name
        parts.append(f"""
    namespace {name} {{
        fn full → Metrics::Code {{
            Metrics::Code::mk({SITE}, {layout}, part, Observed::lib, profile, {end}::input)
        }}

        theorem seed:Sample::Seed(profile, {layout}) {{
            Sample::Seed::mk(Sample::Inputs::mk(by compute, le_of_leb(Refl()), le_of_leb(Refl())),
                le_of_leb(Refl()), Store::Pointers::fetch_iff(_, _, _).mp(by compute),
                by c_initialized, by c_initialized, by c_initialized)
        }}

        theorem returned:Sample::Returned(src, full) {{
            Sample::complete(study, {end}::checked, Refl(), seed)
        }}

        theorem equivalent(t: Store::Subobject::Runtime, a, h: Store::Address, m: Store::Pointers::Heap,
            ok: Store::Subobject::Entry(src, {SITE}, {layout}, t, a, h, m),
            local: Store::Address, env: Services, locked: State, events: List<Event>, out: Metrics::Exit):
            full.returns(src.input(src.original), start(t, {layout}, a, h, m, local), env, locked, events, out)
            ↔ full.returns(src.input(src.replacement), start(t, {layout}, a, h, m, local), env, locked, events, out)
        {{
            {end}::checked.replace(study, ok, local, env, locked, events, out)
        }}
    }}
""")
    return "\n".join(parts) + "}\n"


def controls(out, name, item):
    ns = CALL + name
    parts = [INTRO, f"    namespace {name} {{"]
    names = []
    suffix = item["parts"]["suffix"]
    for key, old, new in [
        ("threshold", b"nevents > 1", b"nevents > 0"),
        ("condition", b"current_timeout == 0", b"current_timeout == 1"),
        ("first_amount", b"nevents - 1", b"nevents - 0"),
        ("second_amount", b"events_waiting += (nevents - 1)", b"events_waiting += (nevents - 2)"),
        ("target", b"events_waiting", b"events"),
        ("operator", b"events +=", b"events ="),
        ("pointer", b"loop->", b"handle->"),
        ("repeat", b"while (0)", b"while (1)"),
        ("truncated", suffix, suffix[:-1]),
        ("extra", b"while (0);", b"while (0); nevents = 0;"),
    ]:
        data = suffix.replace(old, new, 1)
        require(data != suffix, f"no edit for {key}")
        goal = "wrong_" + key
        names.append(goal)
        parts.append(source_text(key, data))
        parts.append(f"""
    theorem {goal}:read({SITE},{ns}::src.input({ns}::src.original),{ns}::part,Expanded::{key})
        = Some((Owner::Stop::mk(Store::Subobject::Method::subtract, {SITE}.lock), ordinary)) {{ Refl() }}
""")
    for key, src, field, old, new in [
        ("type_name", "uv_metrics_alias", "metrics_type", b"uv_metrics_t", b"another_t"),
        ("pointer_type", "slot", "slot", b"void", b"int"),
        ("signed", "uv_metrics", "metrics", b"uint64_t events;", b"int64_t events;"),
        ("nested_type", "uv__loop_metrics", "nested", b"uv_metrics_t", b"another_t"),
        ("timeout_type", "uv__loop_internal_fields", "fields", b"int current_timeout", b"unsigned current_timeout"),
    ]:
        data = item["parts"][src].replace(old, new, 1)
        require(data != item["parts"][src], f"no edit for {key}")
        goal = "wrong_" + key
        names.append(goal)
        parts.append(source_text(key, data))
        parts.append(f"""
    fn changed_{key} → Header {{ input.header with {{ {field} = Expanded::{key} }} }}
    theorem {goal}:changed_{key}.read() = Some(input.linux) {{ Refl() }}
""")
    for index in range(len(metrics_inputs.KEYS)):
        values = [item["report"]["layout"][k] for k in metrics_inputs.KEYS]
        values[index] += 1
        goal = f"layout_{index}"
        names.append(goal)
        parts.append(f"""
    theorem {goal}:table(Owner::Measured::{name}::layout, input.linux) = {values} {{ Refl() }}
""")
    text = "import self::metrics;\n" + "\n".join(parts) + "\n    }\n}\n"
    refuses(out / "negative.hthr", text, names)
    return names


def run(args):
    stamp, results, pairs = collect(args.queues, args.clients)
    args.out.mkdir()
    jobs = extract(args.clients, results, args.out)
    items = metrics_inputs.collect(args.clients, args.out)
    builds = {p["name"]: check_inputs(p, jobs, items) for p in pairs}
    require(set(items) == set(builds.values()), "different metrics targets")
    path = args.out / "receipt.json"
    receipt = dict(status="checking", experiment=stamp, builds={k: v["report"] for k, v in items.items()},
                   jobs=queue_callback.report(jobs), pairs=builds, proofs={})
    save(path, receipt)
    for name, text in [("owner", owner_source.proposal(pairs)), ("library", queue_proof.propose(results)),
                       ("callback", queue_callback.propose(results, pairs, jobs)), ("metrics", propose(pairs, builds, items)),
                       ("complete", completed(pairs))]:
        receipt["proofs"][name] = prove(args.out, name, text)
        save(path, receipt)
    if args.controls:
        first = pairs[0]["name"]
        receipt["refused"] = controls(args.out, first, items[builds[first]])
    require((stamp, results, pairs) == collect(args.queues, args.clients), "callback inputs changed")
    for name, proof in receipt["proofs"].items():
        verify_replay(args.out, name, proof)
    receipt["status"] = "checked"
    save(path, receipt)
    print(len(pairs), "verified pairs. See", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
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
