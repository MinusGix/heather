#!/usr/bin/env python3
"""Read the work callback through its dequeue loop and compose it with the verified queue library."""

import argparse
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import save
from owner import prove
import owner_source
from queue_evidence import collect
from queue_jobs import extract, values
import queue_proof
from read import sha256, source_text


INTRO = """import examples::c::queue::site;
import self::owner;
import self::library;
import std::core::option;
import std::data::list::list;

namespace C::Source::Links::Queue::Callback::Measured {
"""

SITE = "Owner::Measured::site"


def key_for(pair, jobs):
    objects = [pair["programs"][k]["pool"]["object_sha256"] for k in ("original", "changed")]
    keys = [k for k, job in jobs.items() if objects == job["objects"]
            and pair["data"]["prefix"] == job["prefix"] and pair["data"]["replacement"] == job["replacement"]]
    require(len(keys) == 1, "expected one build with both recorded callback inputs and objects")
    return keys[0]


def fragments(label, parts):
    return "\n".join(source_text(label + "_" + k, parts[k]) for k in ("member", "job", "error", "rest"))


def pack(label):
    fields = ", ".join("Expanded::" + label + "_" + k for k in ("member", "job", "error", "rest"))
    return "Section::mk(" + fields + ")"


def assertions(pair, key, results, jobs):
    label = pair["name"]
    ns = "Owner::Measured::" + label
    loc = results[key]["layout"]["loop"]
    vals = values(results[key], jobs[key])
    return f"""
    namespace {label} {{
        fn src → Owner::Slices {{ {ns}::source }}
        fn part → Section {{ {pack(key)} }}
        fn profile → Profile {{ Profile::mk({loc}, {vals[-1]}) }}
        fn inputs → List<ℕ> {{ {vals} }}

        theorem first:part.read(Observed::lib,{SITE},src.input(src.original))
            = Some(profile.plan({SITE},Observed::api,Store::Subobject::Method::subtract)) {{ Refl() }}

        theorem last:part.read(Observed::lib,{SITE},src.input(src.replacement))
            = Some(profile.plan({SITE},Observed::api,Store::Subobject::Method::stored)) {{ Refl() }}

        theorem places:Places(profile,{ns}::layout,inputs) {{
            Places::mk(Refl(),Refl(),Refl(),le_of_leb(Refl()),le_of_leb(Refl()))
        }}

        theorem study:Study(src,{SITE},{ns}::measured,{ns}::layout,
            part,Observed::lib,Observed::api,profile,inputs) {{
            Study::mk({ns}::edit,Observed::shape,first,last,Observed::established,places)
        }}
    }}
"""


def propose(results, pairs, jobs):
    body = [INTRO] + [fragments(key, item["parts"]) for key, item in jobs.items()]
    for p in pairs:
        key = key_for(p, jobs)
        body.append(assertions(p, key, results, jobs))
    return "\n".join(body) + "\n}\n"


def report(jobs):
    builds = {}
    for key, job in jobs.items():
        builds[key] = dict(layout=job["offsets"], code={k: sha256(v) for k, v in job["parts"].items()},
                           objects=job["objects"],
                           before=job["before"], after=job["after"],
                           probe={k: job["table"][k] for k in ("input_sha256", "object_sha256", "values")})
    return builds


def concrete(pairs):
    result = ["""import examples::c::queue::sample_test;
import self::callback;
import std::data::list::list;

namespace C::Source::Links::Queue::Callback::Measured {
"""]
    for pair in pairs:
        name = pair["name"]
        layout = "Owner::Measured::" + name + "::layout"
        result.append(f"""
    namespace {name} {{
        theorem heap:Sample::Inputs(profile, {layout}) {{
            Sample::Inputs::mk(by compute, le_of_leb(Refl()), le_of_leb(Refl()))
        }}

        theorem exact(out: State, events: List<Event>,
            ran:part.execute(Observed::lib, src.input(src.original), {SITE}, {layout}, profile,
                Sample::initial({layout}, profile), Sample::services({layout}), Sample::locked(profile, {layout}), out, events)):
            events = Sample::trace(profile)
        {{
            Sample::only(study, heap, ran)
        }}

        theorem completed:Sample::Completed(src, {SITE}, {layout}, part, Observed::lib, profile) {{
            Sample::test(study, Refl(), heap)
        }}
    }}
""")
    return "\n".join(result) + "}\n"


def controls(dest, pair, results, jobs):
    """Change one token or layout observation at a time, holding the contract fixed."""
    label = pair["name"]
    key = key_for(pair, jobs)
    sample = jobs[key]["parts"]
    changes = [
        ("member", "member", b"wq", b"other"),
        ("tag", "job", b"struct uv__queue", b"struct another"),
        ("callback", "job", b"(*done)", b"(*finished)"),
        ("signature", "job", b"int status", b"unsigned status"),
        ("unlock", "rest", b"uv_mutex_unlock", b"uv_mutex_lock"),
        ("field", "rest", b"wq_mutex", b"another_mutex"),
        ("source", "rest", b"&loop->wq", b"&loop->other"),
        ("test", "rest", b"!", b""),
        ("head", "rest", b"uv__queue_head", b"uv__queue_next"),
        ("remove", "rest", b"uv__queue_remove", b"uv__queue_init"),
        ("parent", "rest", b"__builtin_offsetof", b"offset"),
        ("condition", "rest", b"==", b"!="),
        ("constant", "rest", b"UV_ECANCELED", b"0"),
        ("callee", "rest", b"->done", b"->work"),
        ("argument", "rest", b"(w, err)", b"(w, 0)"),
        ("increment", "rest", b"nevents++", b"nevents--"),
    ]
    parts = [INTRO, "    namespace " + label + " {\n"]
    names = []
    for name, field, old, new in changes + [("value", "error", b"", b"")]:
        changed = sample[field].replace(old, new, 1) if old else b"UV_ECANCELED = (-1),"
        require(changed != sample[field], f"control failed to edit {field} {old}")
        parts.append(source_text(name, changed))
        names.append("wrong_" + name)
        parts.append(f"""
    fn changed_{name} → Section {{ part with {{ {field} = Expanded::{name} }} }}

    theorem wrong_{name}:changed_{name}.read(Observed::lib,{SITE},src.input(src.original))
        = Some(profile.plan({SITE},Observed::api,Store::Subobject::Method::subtract)) {{ Refl() }}
""")
    for index in (4, 10, 13, 15, 19):
        inputs = values(results[key], jobs[key])
        inputs[index] += 1
        names.append("layout_" + str(index))
        parts.append(f"""
    theorem layout_{index}:profile.table(Owner::Measured::{label}::layout) = {inputs} {{ Refl() }}
""")
    text = "import self::callback;\n" + "\n".join(parts) + "\n    }\n}\n"
    refuses(dest / "negative.hthr", text, names)
    return names


def run(args):
    stamp, results, pairs = collect(args.queues, args.clients)
    args.out.mkdir()
    jobs = extract(args.clients, results, args.out)
    results_by_build = report(jobs)
    path = args.out / "receipt.json"
    receipt = dict(status="checking", experiment=stamp, builds=results_by_build,
                   pairs={p["name"]: key_for(p, jobs) for p in pairs}, proofs={})
    save(path, receipt)
    for name, text in [("owner", owner_source.proposal(pairs)), ("library", queue_proof.propose(results)),
                       ("callback", propose(results, pairs, jobs)), ("sample", concrete(pairs))]:
        receipt["proofs"][name] = prove(args.out, name, text)
        save(path, receipt)
    if args.controls:
        receipt["refused"] = controls(args.out, pairs[0], results, jobs)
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
