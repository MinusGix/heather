#!/usr/bin/env python3
"""Prove or refute all five-statement move schedules. Optionally time each source edit."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
from statistics import median
import subprocess

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from link_proposal import propose
from owner import prove
import queue_evidence
import queue_orders as orders
import queue_proof
from read import sha256, source_text


IMPORTS = """import self::{module};
import examples::c::queue::orders;
"""


def case(name, text, kind, context):
    """Only the expanded C goes in. The caller cannot supply an AST for this edit."""
    if kind == "same":
        proof = f"""theorem edit:Same({context}::api.move,program) {{
        Same::mk(λ w env m h => by c_links_same(h,[0,1]), λ w env m h => by c_links_same(h,[0,1]))
    }}

    theorem correct:Example::Correct({context}::api.move,program) {{ Example::all(edit) }}"""
    else:
        tag = "uninitialized" if kind == "early" else "changed"
        proof = f"""theorem result:Example::observe(program) = Example::Outcome::{tag} {{ by compute }}

    theorem incorrect:¬Example::Correct({context}::api.move,program) {{
        Example::{kind}({context}::established.move,result)
    }}"""
    return f"""
namespace C::Source::Links::Queue::{name} {{
{source_text("input", text)}
    fn program → Code {{ checked(candidate({context}::lib,b"{name}",Expanded::input)) }}
    {proof}
}}
"""


def gates(edits, saved=False):
    module, context = ("saved", "Saved") if saved else ("source", "Observed")
    return IMPORTS.format(module=module) + "".join(case(k, v, t, context) for k, (v, t) in edits.items())


def snapshot(text):
    bodies = [text[k] for k in queue_proof.NAMES]
    literal = propose(text["node"], bodies)
    require(literal == propose(text["node"], bodies, target="windows"), "target-specific Clang tree")
    return """import self::source;
import examples::c::queue::orders;
import std::core::option;
import std::core::bool;

namespace C::Source::Links::Queue::Saved {
""" + literal + """
    fn api → Routines { checked(routines(lib)) }

    theorem parse: Observed::input = Some(lib) { by compute }
    theorem same: Observed::lib = lib { by compute }
    theorem routines_match: Observed::api = api { by compute }

    theorem established:Verified(api) {
        rw(-routines_match);
        Observed::established
    }
}
"""


def stale(dest, text):
    """Change the proposal, keeping the original bytes in the proof obligation."""
    from field_checks import refuses

    cases = [
        ("bad_path", "head", b"q->next", b"q->prev"),
        ("bad_call", "move", b"h->next", b"h->prev"),
        ("bad_qualifier", "empty", b"const ", b""),
        ("bad_slot", "node", b"next;", b"other;"),
    ]
    blocks = ["import self::source;\nimport std::core::option;\nnamespace C::Source::Links::Queue {\n"]
    for name, key, old, new in cases:
        require(text[key].count(old) == 1, f"ambiguous edit {name}")
        changed = {**text, key: text[key].replace(old, new)}
        if key == "node":
            # A valid declaration with members in the opposite order.
            changed[key] = changed[key].replace(b"prev;", b"next;").replace(b"other;", b"prev;")
        tree = propose(changed["node"], [changed[k] for k in queue_proof.NAMES])
        blocks.append(f"namespace Stale_{name} {{\n{tree}\ntheorem {name}:Observed::input = Some(lib) "
                      "{ by compute }\n}\n")
    refuses(dest / "negative.hthr", "".join(blocks) + "}\n", [case[0] for case in cases], marker="error:")
    print("Refused", len(cases), "stale library proposals", flush=True)
    return [case[0] for case in cases]


def load(path):
    return json.loads(path.read_bytes())


def verify_orders(root, key, selected, edits, row):
    target, compiler = key.split("_")
    folder = root / target / compiler
    src, exp = folder / "orders.c", folder / "orders.i"
    obj = folder / ("orders.obj" if target == "windows" else "orders.o")
    exe = folder / ("orders.exe" if target == "windows" else "orders")
    for label, file in (("source", src), ("expanded", exp), ("object", obj), ("image", exe)):
        require(digest(file) == row[label], f"{key} changed {label}")
    require(src.read_bytes() == orders.program(edits), "different schedules")
    orders.validate_source(exp.read_bytes(), selected, edits)
    commands = row["commands"]
    require(len(commands) == 3 and commands[0][-3:] == [str(src), "-o", str(exp)]
            and commands[1][-4:] == ["-c", str(exp), "-o", str(obj)]
            and str(obj) in commands[2] and commands[2][-2:] == ["-o", str(exe)], "changed compiler commands")
    raw = "".join(k + "".join(f" {a} {b}" for a, b in pairs) + "\n" for k, pairs in row["observations"].items())
    if target == "windows":
        raw = raw.replace("\n", "\r\n")
    require(sha256(raw.encode()) == row["output"], f"{key} run output changed")
    seen = orders.observations(edits, raw.encode())
    require(sum(sum(pair) for cases in seen.values() for pair in cases) == row["comparisons"], "wrong counts")


def collect(args):
    stamp, results, _ = queue_evidence.collect(args.inputs, args.clients)
    selected = queue_proof.common(results)
    edits = orders.variants(selected["detach_first"])
    base = load(args.proof / "receipt.json")
    require(base["status"] == "checked" and base["experiment"] == stamp
            and sha256(queue_proof.propose(results).encode()) == base["source"]["proposal_sha256"],
            "different libuv source proof")
    verify_replay(args.proof, "source", base["source"])
    record = load(args.orders / "orders.json")
    require(record["harness"] == digest(orders.HARNESS) and record["experiment"] == stamp
            and record["status"] == "observed" and set(record["builds"]) == set(results), "unrelated order experiment")
    require(record["variants"] == {k: dict(sha256=sha256(text), prediction=kind) for k, (text, kind) in edits.items()},
            "different order set")
    for k, row in record["builds"].items():
        verify_orders(args.orders, k, selected, edits, row)
    return selected, edits, dict(experiment=stamp, orders=digest(args.orders / "orders.json"),
                       source=base["source"]["sha256"], variants=record["variants"],
                       builds={k: {a: b for a, b in row.items() if a != "commands"}
                               for k, row in record["builds"].items()})

def interactive(dest, edits, saved):
    """Each edit changes the expanded C. One import check serves all 120 edits."""
    from rapid import session

    names = list(edits)
    paths = []
    for name in names:
        path = dest / (name + ".hthr")
        path.write_text(gates({name: edits[name]}, saved))
        paths.append(path)
    results = session(paths[0], paths)
    rows = dict(zip(names, results.pop("buffers"), strict=True))
    medians = {}
    for kind in ("same", "early", "wrong"):
        values = [rows[n]["microseconds"] for n in names if edits[n][1] == kind]
        medians[kind] = median(values)
        print(kind, len(values), medians[kind] / 1000, "ms per edit at median", flush=True)
    results.update(edits=rows, median_us=medians)
    return results


def run(args):
    text, edits, data = collect(args)
    data["status"] = "checking"
    args.out.mkdir()
    path = args.out / "receipt.json"
    save(path, data)
    shutil.copyfile(args.proof / "source.hthr", args.out / "source.hthr")
    if args.saved:
        data["saved"] = prove(args.out, "saved", snapshot(text))
        data["stale"] = stale(args.out, text)
        save(path, data)
    body = gates(edits, args.saved)
    data["checked"] = prove(args.out, "schedules", body)
    data["counts"] = dict(Counter(kind for _, kind in edits.values()))
    print("Classified", data["counts"], flush=True)
    save(path, data)
    if args.time:
        data["session"] = interactive(args.out, edits, args.saved)
        save(path, data)
    latest, again, current = collect(args)
    require(latest == text, "function bodies changed during replay")
    if args.saved:
        verify_replay(args.out, "saved", data["saved"])
    require(edits == again and all(data[k] == v for k, v in current.items()), "inputs changed during replay")
    require(digest(args.out / "source.hthr") == current["source"], "changed imported proof")
    verify_replay(args.out, "schedules", data["checked"])
    data["status"] = "checked"
    save(path, data)
    print("Checked", path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inputs", type=Path, help="queue_inputs.py output")
    cli.add_argument("clients", type=Path, help="owner_clients.py output")
    cli.add_argument("proof", type=Path, help="queue_proof.py output")
    cli.add_argument("orders", type=Path, help="queue_orders.py output")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--saved", action="store_true", help="check and reuse a Clang proposal for the library")
    cli.add_argument("--time", action="store_true", help="also use proof_edit on the 120 separate proposals")
    args = cli.parse_args()
    for field in ("inputs", "clients", "proof", "orders", "out"):
        setattr(args, field, getattr(args, field).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run from the checkout root with a fresh output directory")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
