#!/usr/bin/env python3
"""Relate the two compiled uv__work_done loops to the same source events."""

import argparse
import json
from pathlib import Path
import subprocess

import dequeue_assembly as asm
from field_checks import refuses
from k1 import ROOT, heather, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import owner_evidence
import owner_linked
import queue_assembly
from owner_provider import SIDES
import queue_agreement
from read import sha256


IMPORTS = """import examples::c::dequeue::client;
import self::detach;
import self::paths;
"""


def rows(pair):
    return {side: pair["programs"][version]["pool"] for version, side in SIDES.items()}


def arguments(name):
    if name.startswith("Linux"):
        return "(first, second: Work::Linux::Policy)", "(first)", "(second)", "(first, second)"
    return "", "", "", ""


def conclusion(name):
    source = f"Detach::Observed::{name}"
    args, left, right, both = arguments(name)
    inputs = (f"{source}::sources, {source}::Before::version{left}, {source}::After::version{right}, "
              "Before::plan, After::plan")
    return IMPORTS + f"""
namespace C::Object::Dequeue::Observed::{name} {{
    theorem checked{args}: Linked({inputs}) {{
        Linked::mk({source}::both{both}, Before::checked{left}, After::checked{right})
    }}

    theorem loops{args}: Agreement({inputs}) {{
        checked{both}.agreement
    }}
}}
"""


def paths(pair):
    return asm.IMPORTS + "\n".join(asm.module(row, pair["name"], side) for side, row in rows(pair).items())


def summary(pair):
    result = {}
    for side, row in rows(pair).items():
        result[side] = dict(pc=row["linked"]["address"], object=row["object_sha256"],
                            image=row["linked"]["sha256"], bytes=row["bytes_sha256"],
                            points=asm.parts(row), local=asm.marker(row),
                            registers=dict(zip(["cursor", "marker", "counter", "status"], asm.registers(row))))
    return dict(theorem=f"C::Object::Dequeue::Observed::{pair['name']}::loops", sides=result)


def controls(dest, pair):
    """Make each claim refer to the same checked link and change one obligation."""
    name = pair["name"]
    block = [asm.IMPORTS, "import self::paths;", f"namespace C::Object::Dequeue::Observed::{name} {{"]
    claims = []

    def reject(key, goal, proof="Refl()"):
        claims.append(key)
        block.append(f"    theorem {key}: {goal} {{ {proof} }}")

    for side, row in rows(pair).items():
        plan = f"{side}::plan"
        p = asm.parts(row)
        a = f"Work::Observed::{name}::{side}::instance.route.body"
        local = f"{side}::local"
        wrong = 'b"uv__work_done"'
        marker = 'b"uv__cancelled"'
        def pointed(change, expected=marker, target=plan + ".marker", selector=local):
            reject(change + "_" + side, f"Reloc::PointsAt({a}, {expected}, {target}, {selector})",
                   f"by c_local({expected})")
        pointed("spelling", expected=wrong)
        pointed("address", target=f"{plan}.marker + 1")
        block.append(f"    fn bad_{side} → Reloc::Local {{ {local} with {{ at = {local}.at + 1 }} }}")
        pointed("location", selector=f"bad_{side}")
        reject(f"middle_{side}", f"{plan}.back = {p['call'] + 1}")
        reject(f"swapped_{side}", f"{plan}.body = {plan}.exit")
        call = next(x for x in row["lines"] if x["offset"] == p["call"])
        data = queue_assembly.literal(bytes.fromhex(call["bytes"]))
        instr = asm.normalize(call)
        require(instr and "callIndirect" in instr and "bv(16, 64)" in instr, "expected job->done")
        changed = instr.replace("bv(16, 64)", "bv(24, 64)")
        reject(f"worker_{side}", f"Lift::candidate({side}::features, {data}).get(Triv).instr = {changed}")
        target = "Target::" + row["abi"]
        start = row["linked"]["address"]
        args = f"{side}::features, {side}::lines"
        before = f"Detach::Observed::{name}::{side}::plan"
        reject(f"status_{side}", f"{plan}.First({target}, {before}, {start}, bv(0, 32), {args})", f"{side}::first")
        direction = "descending" if queue_assembly.packed(row) else "ascending"
        block.append(f"    fn flipped_{side} → Plan {{ {plan} with {{ direction = Direction::{direction} }} }}")
        reject(f"count_{side}", f"flipped_{side}.Next({target}, {args})", f"{side}::next")
    block.append("}")
    # Reading the whole symbol table for a wrong spelling can give a generic
    # kernel rejection. Require an error at every site and both short diagnostics.
    refuses(dest / "negative.hthr", "\n".join(block) + "\n", claims,
            "type mismatch", "expected a direct reference to the local function",
            "resolved local address differs", marker="c_local")
    print(f"  rejected {len(claims)} changes to marker, call, control flow and counter", flush=True)
    return claims


def inputs(src, clients):
    stamp, det = queue_agreement.inputs(src)
    receipt, pairs = owner_evidence.collect(clients)
    require(det["inputs"]["clients"] == receipt, "these are different queue executables")
    require([p["name"] for p in pairs] == list(det["pairs"]), "different host/compiler pair list")
    for pair in pairs:
        key = pair["name"]
        for version in SIDES:
            row = pair["programs"][version]["pool"]
            here = det["pairs"][key]["sites"]["links"]["sides"][version]
            require(row["linked"]["sha256"] == here["image"] and row["linked"]["map_sha256"] == here["link_map"]
                    and owner_linked.report(row) == here["callback"], f"wrong callback at {key} {version}")
    return dict(detach=stamp, clients=receipt), det, pairs


def validate(path, stamp, det, pairs):
    data = json.loads(path.read_bytes())
    require(data["inputs"] == stamp and list(data["pairs"]) == list(det["pairs"]), "different inputs")
    for pair in pairs:
        name = pair["name"]
        item = data["pairs"][name]
        require(item["sites"] == summary(pair), f"changed loop reports in {name}")
        dest = path.parent / name
        entry = det["pairs"][name]
        sources = dict(entry["imports"], detach=entry["proof"])
        require(item["imports"] == {s: x["sha256"] for s, x in sources.items()}, f"changed imports for {name}")
        for key, expected in item["imports"].items():
            require(digest(dest / (key + ".hthr")) == expected, f"changed {name} {key}")
        require(item["paths"]["proposal_sha256"] == sha256(paths(pair).encode())
                and item["paths"]["sha256"] == digest(dest / "paths.hthr"), f"changed paths for {name}")
        require(item["proof"]["proposal_sha256"] == sha256(conclusion(name).encode()), f"changed client for {name}")
        verify_replay(dest, "dequeue", item["proof"])
    return data


def run(args):
    stamp, det, pairs = inputs(args.detach, args.clients)
    args.out.mkdir()
    path = args.out / "receipt.json"
    record = dict(status="checking", inputs=stamp, pairs={})
    save(path, record)
    for pair in pairs:
        name = pair["name"]
        print(name, flush=True)
        dest = args.out / name
        deps = queue_agreement.copy(args.detach / name, dest, det["pairs"][name])
        proposal = paths(pair)
        source = dest / "paths.hthr"
        source.write_text(proposal)
        heather("fmt", "--write", "--quiet", source, seconds=600)
        code = dict(proposal_sha256=sha256(proposal.encode()), sha256=digest(source))
        proof = prove(dest, "dequeue", conclusion(name))
        rejected = controls(dest, pair) if args.controls else []
        record["pairs"][name] = dict(imports=deps, paths=code, sites=summary(pair), proof=proof, negative=rejected)
        save(path, record)
    checked = validate(path, *inputs(args.detach, args.clients))
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("detach", type=Path, help="trusted queue_detach.py results")
    cli.add_argument("clients", type=Path, help="the same trusted owner_clients.py results")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--controls", action="store_true", help="also check rejection of altered claims")
    args = cli.parse_args()
    for k in ("detach", "clients", "out"):
        setattr(args, k, getattr(args, k).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
