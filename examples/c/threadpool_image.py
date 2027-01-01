#!/usr/bin/env python3
"""Check the completion handler and application setter in each program that returned a token observation."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check import literal
from field_checks import refuses
import footprint
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from linked_image import Image
import notify_assembly
from owner import prove
import owner_evidence
import queue_evidence
import spelling
from owner_clients import load
from pool_links import SIDES, function, report
from queue_detach import prepare
from rapid import slice_proof
from read import sha256, source_text
import threadpool_delivery as client
import threadpool_demo as demo


def runtime(folder, clients, pair):
    """Use the actual executable and link map from the trace for every symbol."""
    data = json.loads((folder / "observed.json").read_bytes())
    require(data["status"] == "observed" and data["clients"] == clients
            and data["source"] == digest(client.CLIENT), "different delivery experiment")
    platform, host, compiler = [x.lower() for x in re.findall("[A-Z][a-z]+", pair["name"])]
    directory = folder / platform / host
    sample = data["hosts"][platform + "_" + host]
    path = directory / ("jobs.obj" if platform == "windows" else "jobs.o")
    raw = path.read_bytes()
    src = path.with_suffix(".i").read_bytes()
    span = client.callback(src)
    body = src[slice(*span)]
    require(sha256(src) == sample["expanded"] and span == sample["span"]
            and sha256(raw) == sample["caller"] and sha256(body) == sample["application"],
            "client input changed")
    rows, handlers, cases = {}, {}, {}
    for side, version in SIDES.items():
        name = compiler + "-" + version
        record = sample["links"][name]
        image = directory / (name + (".exe" if platform == "windows" else ""))
        mapping = directory / (name + ".map")
        trace, symbol = (directory / (name + suffix) for suffix in (".trace", ".json"))
        require(digest(trace) == record["trace"] and digest(symbol) == record["record"], "different delivery evidence")
        client.check_trace(image, trace.read_text().splitlines())
        require(record["returns"] == 128, "wrong number of returns")
        entry = load(path, "delivered", image, mapping)
        require(json.loads(symbol.read_bytes()) == entry and entry["linked"]["address"] == record["at"]
                == Image(image, platform).address("delivered") and entry["bytes_sha256"] == record["delivered"]
                and entry["binding"] == "external" and not entry["relocation"]["fields"], "wrong application handler")
        for unit, original in pair["programs"][version].items():
            part = load(Path(original["file"]), original["name"], image, mapping)
            require(original["object_sha256"] == part["object_sha256"]
                    and all(x["linked"]["sha256"] == record["image"] and x["linked"]["map_sha256"] == record["mapping"]
                            for x in (part, entry)), "changed host or threadpool object")
            if unit == "pool":
                require(record["pool"] == part["object_sha256"] and record["callback"] == part["bytes_sha256"],
                        "wrong worker")
                site = function(part, "uv__queue_done", "local")
                require(record["sites"]["uv__queue_done"] == dict(body=site["bytes_sha256"],
                                                                    address=site["linked"]["address"]), "wrong handler")
                rows[side] = site
        handlers[side] = entry
        cases[side] = {k: record[k] for k in ("trace", "returns", "delivered", "at")}
    return dict(body=body, raw=raw, rows=rows, handlers=handlers,
                record=dict(app=sample["application"], expanded=sample["expanded"], span=span, caller=sample["caller"],
                            samples=cases, sites=report(rows)))


def application(name, data):
    """Confirm the symbol's own bytes, decoder, stack frame and actual write effect."""
    entry = data["handlers"]["Before"]
    plan = footprint.Shape(tuple(bytes.fromhex(x["bytes"]) for x in entry["lines"][:2]), 0, 8, write=0)
    for other in data["handlers"].values():
        require(all(other[k] == entry[k] for k in ("file", "object_sha256", "start", "lines", "abi"))
                and bytes.fromhex(other["linked"]["bytes"]).startswith(plan.data), "setter bytes differ")
    item = ("delivered", entry["start"], plan)
    ns = "Client" + name
    part = footprint.part(ns, data["raw"], [item], entry["abi"])
    source = source_text("after", data["body"])
    proposal = spelling.propose(data["body"])
    return footprint.IMPORTS + """
import examples::c::threadpool::returning;
import examples::c::tactic::clear_handler;
import std::core::result;
""" + part + f"""
namespace C::Object::Frame::{ns} {{
{source}

{proposal.declarations("after")}

    theorem parsed: Source::Links::Queue::Callback::Demo::Accepted(Notify::win(abi), Expanded::after) {{
        {proposal.clear()}
    }}

    theorem both: Delivery::Verified(abi, Expanded::after, object, Entry0::code) {{
        Delivery::Verified::mk(parsed, Entry0::accepted)
    }}
}}
"""


def linked(name, data):
    items = [notify_assembly.IMPORTS, """import examples::c::tactic::completion;
import examples::c::detach::step;
import examples::c::threadpool::image;
import self::demo;
import self::objects;
import self::application;
"""]
    caller = "Frame::Client" + name
    c = f"Source::Links::Queue::Callback::Demo::MeasuredCase::{name}::c"
    for side, row in data["rows"].items():
        label = "Completion" + name + side
        ns = f"C::Object::Notify::Observed::{name}::{side}"
        items.append(notify_assembly.definition(row, label, ns, c + ".b.entry.completion()", c + ".b.submit.completion"))
        app = data["handlers"][side]["linked"]
        raw = bytes.fromhex(app["bytes"])
        tail = raw[sum(len(bytes.fromhex(z["bytes"])) for z in data["handlers"][side]["lines"][:2]):]
        items.append(f"""
namespace {ns} {{
    fn address → Linear {{ bv({app["address"]}, 64) }}
    fn observed → List<Byte> {{ {literal(raw)} }}
    fn padding → List<Byte> {{ {literal(tail)} }}
    theorem joined: Source::Links::Queue::Callback::Demo::Image(
        Target::{row["abi"]}, {c}, body, address, observed, {caller}::Expanded::after, {caller}::object) {{
        Source::Links::Queue::Callback::Demo::Image::mk(verified, {caller}::Entry0::code, padding, {caller}::both, Refl())
    }}
}}
""")
    return "\n".join(items)


def native_modules(name, data):
    return dict(application=application(name, data), objects=notify_assembly.object_module(name, data["rows"]),
                linked=linked(name, data))


def controls(folder, name, data):
    caller = f"Client{name}"
    tests = []
    parts = ["""import examples::c::threadpool::image;
import self::application;
import self::linked;
import std::core::option;
import std::data::list::list;
import x86::Thread::Image;
""", f"namespace C::Object::Frame::{caller} {{"]

    def reject(test, statement):
        tests.append(test)
        parts.append(f"    theorem {test}: {statement} {{ Refl() }}")

    src = data["body"]
    stmt = b"req->data = 0;"
    require(src.count(stmt) == 1, "expected a single data assignment for the controls")
    for test, replacement in [
        ("missing", b""), ("different_field", b"req->loop = 0;"),
        ("extra", stmt + b" " + stmt), ("wrong_parameter", b"status->data = 0;"),
    ]:
        text = src.replace(stmt, replacement)
        parts.append(source_text(test, text))
        reject(test, f"Source::Links::Queue::Callback::Demo::Accepted(Notify::win(abi), Expanded::{test})")
    for side, entry in data["handlers"].items():
        value = bytes.fromhex(entry["linked"]["bytes"])
        require(len(value) >= 8 and value[2] in (1, 7) and value[3:8] == b"\x00" * 4 + b"\xc3",
                "need new setter controls")
        ns = f"Notify::Observed::{name}::{side}"
        for test, i, byte in [("wrong_base", 2, value[2] ^ 6), ("one", 3, 1), ("no_return", 7, 0x90)]:
            modified = value[:i] + bytes([byte]) + value[i + 1:]
            reject(f"{test}_{side}", f"{literal(modified)} = Entry0::code.bytes() ++ {ns}::padding")
    parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", tests)
    require(all("Refl()" in s for s in errors), errors)
    print("  rejected", len(tests), "mismatched C bodies and linked bytes", flush=True)
    return tests


def roots(name, build):
    app = f"C::Object::Frame::Client{name}"
    return [demo.DEMO + "::Image::run", demo.DEMO + "::Readout::null", demo.DEMO + "::Accepted::result",
            f"C::Source::Submit::Observed::{build}::inner", app + "::parsed", app + "::Entry0::steps",
            *(f"C::Object::Notify::Observed::{name}::{side}::steps" for side in SIDES)]


def run(args):
    stamp, results, pairs, jobs, items, builds = demo.collect(args)
    tag, owner_pairs = owner_evidence.collect(args.clients)
    require(pairs == owner_pairs, "changed registration")
    delivered = digest(args.executions / "observed.json")
    path = args.out / "receipt.json"
    summary = dict(status="checking", experiment=stamp, clients=tag, executions=delivered, pairs={})
    save(path, summary)

    def generate(p):
        key = builds[p["name"]]
        data = runtime(args.executions, tag, p)
        modules = demo.sources(key, items[key], results[key], [p], jobs[key])
        modules.update(native_modules(p["name"], data))
        return data, modules

    for pair in pairs:
        name = pair["name"]
        print(name, flush=True)
        data, modules = generate(pair)
        folder = args.out / name
        imports = prepare(folder, modules, main="linked")
        proof = prove(folder, "linked", modules["linked"])
        negative = controls(folder, name, data) if args.controls else []
        case = dict(build=builds[name], proof=proof, imports=imports, refused=negative, **data["record"])
        summary["pairs"][name] = case
        if args.replay:
            selected = slice_proof(folder / "linked.hthr", folder / "linked.k1", roots(name, builds[name]), allow_partial=False)
            case["selection"] = selected
            print("  replay in both kernels", selected["ref"]["entries"], "entries", flush=True)
        save(path, summary)

    require((stamp, results, pairs) == queue_evidence.collect(args.queues, args.clients)
            and delivered == digest(args.executions / "observed.json"), "changed inputs")
    for pair in pairs:
        name = pair["name"]
        folder, case = args.out / name, summary["pairs"][name]
        data, modules = generate(pair)
        require(all(case[k] == x for k, x in data["record"].items()), f"changed {name} link")
        verify_replay(folder, "linked", case["proof"])
        for k, text in modules.items():
            info = case["proof"] if k == "linked" else case["imports"][k]
            require(info["proposal_sha256"] == sha256(text.encode())
                    and info["sha256"] == digest(folder / (k + ".hthr")), f"changed {name} {k}")
        if args.replay:
            selected = case["selection"]
            require(selected["roots"] == roots(name, builds[name]) and selected["sha256"] == digest(folder / "linked/proof.k1"),
                    "changed proof selection")
    summary["status"] = "checked"
    save(path, summary)
    print("Checked", len(pairs), "pairs with both completion symbols. See", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("executions", type=Path, help="trusted threadpool_delivery.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--replay", action="store_true", help="replay the source result and instruction paths in both kernels")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.queues = args.queues.resolve()
    args.clients = args.clients.resolve()
    args.executions = args.executions.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a new output directory")
    try:
        run(args)
    except (KeyError, OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
