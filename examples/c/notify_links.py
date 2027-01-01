#!/usr/bin/env python3
"""Link the parsed completion to both local symbols in each pair of executables."""

import argparse
import json
from pathlib import Path
import subprocess

from check import literal
from field_checks import refuses
from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from linked_image import Image
import notify_assembly as asm
import notify_inputs
import notify_source
from owner import prove
from owner_clients import load
from owner_evidence import collect
from queue_detach import prepare
from read import sha256

SIDES = {"Before": "original", "After": "changed"}


def local(pool, name):
    link = pool["linked"]
    image = Path(link["image"])
    row = load(Path(pool["file"]), name, image, Path(link["map"]))
    require(row["object_sha256"] == pool["object_sha256"] and row["section"] == pool["section"]
            and all(row["linked"][k] == link[k] for k in ("sha256", "map_sha256", "image", "map"))
            and row["linked"]["address"] == Image(image, row["target"]).address(name)
            and row["binding"] == "local" and row["features"] == []
            and row["skip"] == 0 and row["length"] == row["bound"], f"wrong local function {name}")
    return row


def select(pair):
    return {side: local(pair["programs"][v]["pool"], "uv__queue_done") for side, v in SIDES.items()}


def report(rows):
    sites = {}
    for side, row in rows.items():
        link = row["linked"]
        require(not row["relocation"]["fields"] and sha256(bytes.fromhex(link["bytes"])) == row["bytes_sha256"],
                "expected relocation-free completion")
        sites[side] = dict(image=link["sha256"], mapping=link["map_sha256"], entry=link["address"],
                           object=row["object_sha256"], start=row["start"], length=row["length"],
                           body=row["bytes_sha256"], instructions=len(row["lines"]))
    return sites


def modules(name, build, item, rows):
    for side, version in SIDES.items():
        require(item["report"][version]["object"] == rows[side]["object_sha256"], "unmatched source")
    return dict(notify=notify_source.propose({build: item}), objects=asm.object_module(name, rows),
                linked=asm.machine(name, build, rows))


def controls(folder, name, build, rows):
    pieces = [asm.IMPORTS, """import examples::c::tactic::completion;
import self::notify;
import self::linked;
"""]
    names = []
    for side, row in rows.items():
        pieces.append(f"namespace C::Object::Notify::Observed::{name}::{side} {{")
        lines = [(z, asm.normalize(z)) for z in row["lines"]]
        t = "Target::" + row["abi"]
        other = "Target::windows" if t == "Target::sysv" else "Target::sysv"
        src = f"Source::Notify::Observed::{build}"
        for key, needle, edit in [
            ("root", "bv(24, 64).neg()", "bv(16, 64).neg()"),
            ("count", "Asm::after(Gpr::rax, 32)", "Asm::after(Gpr::rax, 36)"),
            ("function", "bv(8, 64).neg()", "bv(16, 64).neg()"),
            ("branch", "Cond::equal", "Cond::notEqual"),
            ("jump", "Gpr::rax))))", "Gpr::rdx))))"),
            ("back", "Asm::ret", "Asm::jmp(bv(8, 64))"),
        ]:
            matches = [(z, line) for z, line in lines if needle in line and (key != "jump" or "jmpIndirect" in line)]
            require(len(matches) == 1, f"ambiguous instruction for {key}")
            z, line = matches[0]
            raw = literal(bytes.fromhex(z["bytes"]))
            changed = line.replace(needle, edit)
            goal = f"bad_{side}_{key}"
            names.append(goal)
            pieces.append(f"    theorem {goal}: Lift::candidate([], {raw}).get(Triv).instr = {changed} {{ Refl() }}")
        # Even granting a decode of a different body would not establish
        # the binding obligations. Exercise those checks separately.
        for key, change in [("abi", "abi = " + other), ("static", "r = body.r with { binding = Binding::external }"),
                            ("middle", "r = body.r with { skip = 1 }")]:
            goal = f"bad_{side}_{key}"
            bad = "edited_" + key
            names.append(goal)
            pieces.append(f"""
    fn {bad} → Reloc::Body {{ body with {{ {change} }} }}
    theorem {goal}(d: {bad}.Of(b"uv__queue_done")): Checked({src}::source, {t}, {bad}) {{
        by c_completion({src}::parsed, d, path, exact)
    }}""")
        pieces.append("}")
    refuses(folder / "negative.hthr", "\n".join(pieces) + "\n", names,
            "the completion uses another ABI", "expected a local completion handler", "the body omits its entry")
    print("  rejected", len(names), "changes to entry, ABI and instructions", flush=True)
    return names


def validate(path, stamp, pairs, items):
    data = json.loads(path.read_bytes())
    require(data["clients"] == stamp and data["builds"] == {k: v["report"] for k, v in items.items()}
            and list(data["pairs"]) == [p["name"] for p in pairs], "different inputs")
    builds = notify_source.match_pairs(pairs, items)
    for pair in pairs:
        name = pair["name"]
        entry = data["pairs"][name]
        folder = path.parent / name
        rows = select(pair)
        key = builds[name]
        require(entry["build"] == key and entry["sites"] == report(rows), "different completion")
        sources = modules(name, key, items[key], rows)
        require(set(entry["imports"]) == set(sources) - {"linked"}, "different module list")
        for k, text in sources.items():
            info = entry["proof"] if k == "linked" else entry["imports"][k]
            require(info["proposal_sha256"] == sha256(text.encode())
                    and info["sha256"] == digest(folder / (k + ".hthr")), f"changed {name} {k}")
        verify_replay(folder, "linked", entry["proof"])
    return data


def run(args):
    stamp, pairs = collect(args.clients)
    args.out.mkdir()
    items = notify_inputs.collect(args.clients, args.out)
    builds = notify_source.match_pairs(pairs, items)
    path = args.out / "receipt.json"
    data = dict(status="checking", clients=stamp, builds={k: v["report"] for k, v in items.items()}, pairs={})
    save(path, data)
    for pair in pairs:
        name = pair["name"]
        print(name, flush=True)
        folder = args.out / name
        key = builds[name]
        rows = select(pair)
        sources = modules(name, key, items[key], rows)
        imports = prepare(folder, sources, main="linked")
        proof = prove(folder, "linked", sources["linked"])
        negative = controls(folder, name, key, rows) if args.controls else []
        data["pairs"][name] = dict(build=key, proof=proof, imports=imports, sites=report(rows), negative=negative)
        save(path, data)
    checked = validate(path, *collect(args.clients), items)
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
