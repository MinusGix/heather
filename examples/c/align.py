#!/usr/bin/env python3
"""Exercise alignment at a scalar import. Uses an existing migrate.py run on Linux x86-64."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from audit import symbols
from check import HERE, ROOT, check, literal, require
from linked_image import Image
from migrate import tools
from migration_proof import target
from read import invoke, sha256


def digest(f):
    return sha256(f.read_bytes())


# The tracer receives an array pointer and observes, but never reads,
# its allocation. Restrict the runtime comparison to these measured
# integer-only paths, including the diagnostic with an unusual entry RSP.
START = {"bare": "", "subtract": "4883ec08", "push": "50", "local": "4883ec184889e6",
         "realign": "554889e54883e4f04883ec104889e6"}
END = {"bare": ("c3",), "subtract": ("4883c408c3",), "push": ("59c3", "58c3"),
       "local": ("4883c418c3",), "realign": ("c9c3", "4889ec5dc3")}


def inspect(path, realign):
    image = Image(path, "linux")
    table = symbols(path)
    data = {}
    for name in ("via_c", "measured", "checked_bound", "observed", "compressBound_z"):
        start, size = (table[name][k] for k in ("offset", "size"))
        at, code = image.block(start, size, b"CODE")
        data[name] = {"address": start, "offset": at, "bytes": code.hex()}
    require(table["__wrap_compressBound_z"]["offset"] == data["measured"]["address"], "missing measured alias")
    # Resolve the call in each prefix from the actual linked bytes.
    for name, kinds, dest in (("checked_bound", ["bare", "subtract"], "measured"),
                              ("via_c", ["subtract", "push"], "measured"),
                              ("measured", ["realign" if realign else "local"], "observed")):
        item = data[name]
        hits = [k for k in kinds if item["bytes"].startswith(START[k] + "e8")]
        require(len(hits) == 1, f"unrecognized call prefix for {name}")
        kind, = hits
        site = len(START[kind]) // 2
        code = bytes.fromhex(item["bytes"])
        require(code[site + 5:].hex() in END[kind], f"unexpected return sequence for {name}")
        entry = target(code[site:site + 5], item["address"] + site)
        require(entry == data[dest]["address"], f"call from {name} misses {dest}")
        d = int.from_bytes(code[site + 1:site + 5], "little", signed=True)
        item.update(kind=kind, prefix=code[:site + 5].hex(), displacement=d, destination=entry)
    witness = data["observed"]
    code = bytes.fromhex(witness["bytes"])
    require(len(code) == 14 and code[:5].hex() == "83e60f8935" and code[9] == 0xe9,
            "unexpected alignment observer")
    slot = witness["address"] + 9 + int.from_bytes(code[5:9], "little", signed=True)
    objects = invoke(["nm", "-anS", "--defined-only", path])
    entries = re.findall(rb"^([0-9a-f]+) +([0-9a-f]+) b seen$", objects, re.M)
    require([(int(a, 16), int(n, 16)) for a, n in entries] == [(slot, 4)], "store did not select seen")
    witness["seen"] = slot
    final = witness["address"] + 14 + int.from_bytes(code[10:], "little", signed=True)
    require(final == data["compressBound_z"]["address"], "observer did not reach the zlib leaf")
    return {**image.identity(), **data}


def build(root, folder, label, cc, evidence, data):
    source = HERE / "alignment"
    archive = root / label / "libz.a"
    wrapper = root / "wrapper.o"
    require(digest(archive) == evidence["source"]["archive_sha256"], "library differs from migration")
    version = invoke([cc, "--version"]).decode().splitlines()[0]
    require(version == evidence["version"], f"wrong compiler version for {label}")
    folder.mkdir()
    base = [cc, "-Wall", "-Wextra", "-Werror", "-O2", "-std=c17", "-fPIE"]
    flags = [*base, "-I", root / label, "-I", root, "-I", root / "source"]
    driver, via = folder / "client.o", folder / "via.o"
    steps = []

    def run(args):
        steps.append(list(map(str, args)))
        subprocess.run(args, check=True)

    run([*flags, "-c", source / "client.c", "-o", driver])
    run([*flags, "-fno-optimize-sibling-calls", "-c", source / "via.c", "-o", via])
    keys = [driver, via, archive, wrapper]
    stable = {p: digest(p) for p in keys}
    trials = []
    n = len(data.splitlines())
    require(n > 0, "empty input")
    for realign in (False, True):
        name = "realigned" if realign else "ordinary"
        obj, exe = folder / (name + ".o"), folder / name
        extra = ["-mstackrealign"] if realign else []
        saved = folder / (name + ".i")
        run([*flags, *extra, "-E", source / "trace.c", "-o", saved])
        expanded = saved.read_bytes()
        start, = [m.start() for m in re.finditer(rb"(?m)^z_size_t observed\(", expanded)]
        interval = expanded[start:]
        run([*base, *extra, "-c", saved, "-o", obj])
        require(saved.read_bytes() == expanded, "expanded input changed during compilation")
        run([cc, "-pie", driver, via, wrapper, obj, "-Wl,--wrap=compressBound_z,--defsym=__wrap_compressBound_z=measured",
             archive, "-o", exe])
        measured = inspect(exe, realign)
        require(measured["compressBound_z"]["bytes"] == evidence["links"][0]["inner"]["bytes"],
                "zlib leaf changed from the original build")
        require(all(digest(p) == before for p, before in stable.items()), "input changed between links")
        counts = list(map(int, invoke([exe], data).split()))
        aligned = realign or measured["checked_bound"]["kind"] == "subtract"
        require(counts == [n, n, 0, n, 0, n if aligned else 0, 0 if aligned else n],
                f"unexpected counts for {label} {name}: {counts}")
        require(digest(exe) == measured["sha256"], "observed a different executable")
        trials.append({**measured, "realign": realign, "counts": counts, "object_sha256": digest(obj),
                       "expanded_sha256": sha256(expanded), "span": [start, len(expanded)],
                       "fragment": interval.decode("ascii")})
        print(label, name, "trials, direct 0/8, C 0/8, Heather 0/8:", *counts, flush=True)
    return {"version": version, "commands": steps, "fixed": {p.name: h for p, h in stable.items()}, "trials": trials}


def site(item):
    d = item["displacement"] % (1 << 64)
    return f'Site::mk({item["address"]:#x}, {literal(bytes.fromhex(item["prefix"]))}, {d:#x})'


def sample(key, paths, name):
    """Prove a specific dword value at the actual store, for all initial inputs."""
    start = paths[name]
    form = start["kind"]
    observed = paths["observed"]
    payload = bytes.fromhex(observed["bytes"])[:9]
    disp = int.from_bytes(payload[5:9], "little", signed=True)
    cell = observed["address"] + 9 + disp
    key = key + ("_outer" if name == "checked_bound" else "_via_c")
    answer = 8 if form == "bare" and not paths["realign"] else 0
    accepted = str(answer == 0).lower()
    word = "Word::mk(le_of_leb(Refl()), le_of_leb(Refl()))"
    within = "Fits::mk(" + word + ", " + word + ")"
    return f"""    fn {key} → Sample {{
        Sample::mk(Route::mk(Forward::{form}, {str(paths["realign"]).lower()},
            {site(start)},
            {site(paths["measured"])},
            {observed["address"]:#x}),
            {literal(payload)}, {disp % (1 << 64):#x}, {cell:#x})
    }}

    theorem {key}_code: CheckedSample({key}) {{
        let p := {key}.path;
        CheckedSample::mk(Verified::mk(
            Checked::mk(Refl(), Code::encoded([], p.caller.prefix().code(p.first.displacement), Refl()),
                Refl(), le_of_leb(Refl())),
            Checked::mk(Refl(), Code::encoded([], probe(p.realigned).code(p.inner.displacement), Refl()),
                Refl(), le_of_leb(Refl()))),
            Refl(), Code::encoded([], Observer::code({key}.delta), Refl()), Refl())
    }}

    theorem {key}_placed: Loaded({key}) {{
        Loaded::mk(Refl(), Refl(),
            {within},
            {within})
    }}

    theorem {key}_result(seed: View): AtStore({key}, seed, text, request, {answer}, {accepted}) {{
        compare({key}, seed, text, request, {answer}, {accepted}, parsed, le_of_leb(Refl()),
            dvd_refl(16, le_of_leb(Refl())), {key}_code, {key}_placed, Refl(), Refl())
    }}"""


def proof(builds):
    texts = {row["fragment"] for build in builds.values() for row in build["trials"]}
    require(len(texts) == 1, "the C subject differs between builds")
    terms = [f"""    fn text → Source::Text {{ b{json.dumps(texts.pop())} }}

    fn request → Source::Local::Call {{ Source::Local::Call::mk(b"measured", b"observed", 16, 16) }}

    theorem parsed: Source::Local::read(text) = Some(request) {{ Refl() }}"""]
    for label, build in builds.items():
        for row in build["trials"]:
            key = label + ("_realigned" if row["realign"] else "_ordinary")
            terms.extend(sample(key, row, name) for name in ("checked_bound", "via_c"))
    return """// The code ranges are extracted from the linked files using GNU binutils.
import examples::c::alignment::requirement;
import x86::Thread::Encoded;
import x86::Thread::Image;
import x86::Thread::View::{ View };
import std::num::nat;
import std::core::option;

namespace C::Alignment::Example {
""" + "\n\n".join(terms) + "\n}\n"


def controls(out, builds):
    """Change one declaration or one machine fact at a time in a copy of the evidence."""
    from field_checks import refuses
    out.mkdir()
    row = builds["gcc"]["trials"][0]
    require(not row["realign"], "expected the ordinary gcc case")
    # Retain the ordinary Heather-to-C path only.
    text = proof({"gcc": {"trials": [row]}})
    text = text[:text.index("    fn gcc_ordinary_via_c")] + "}\n"
    goal = "gcc_ordinary_outer_code"
    result = "gcc_ordinary_outer_result(seed: View)"
    bare = row["checked_bound"]["kind"] == "bare"
    correct = "request, 8, false" if bare else "request, 0, true"
    reversed_claim = "request, 8, true" if bare else "request, 0, false"
    require(text.count("_Alignas(16)") == 1 and text.count(correct) == 2, "unexpected proof text")
    # A different declared alignment changes this single C obligation.
    # No claim that the same file was compiled from this alternative C.
    declared = text.replace("_Alignas(16)", "_Alignas(8)")
    weaker = declared.replace('b"observed", 16, 16', 'b"observed", 8, 16').replace(
        "request, 8, false", "request, 8, true").replace("dvd_refl(16, le_of_leb(Refl()))", "Refl()")
    example = out / "other_requirement.hthr"
    example.write_text(weaker)
    check(example, wire=example.with_suffix(".k1"), seconds=1200, arena_fuel=3_000_000_000)
    call = row["checked_bound"]
    d = call["displacement"] + 1
    changed = {**call, "displacement": d, "prefix": call["prefix"][:-8] + d.to_bytes(4, "little", signed=True).hex()}
    at = row["observed"]["seen"]
    for name, claim, edit in (
        ("source", "parsed", declared),
        ("destination", goal, text.replace(site(call), site(changed))),
        ("store", goal, text.replace(f", {at:#x})", f", {at + 4:#x})")),
        ("claim", result, text.replace(correct, reversed_claim)),
    ):
        require(edit != text, f"missing change for {name}")
        refuses(out / (name + ".hthr"), edit, claim)
        print("Rejected change to", name, "at", claim, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("migration", type=Path, help="trusted directory with links.json from migrate.py")
    cli.add_argument("--out", type=Path, required=True, help="a new output directory")
    cli.add_argument("--extra-gcc", action="append", default=[], metavar="CC")
    cli.add_argument("--controls", action="store_true", help="test changed source, targets and verdict")
    cli.add_argument("--require-aligned", action="store_true", help="also fail on an observed alignment violation")
    args = cli.parse_args()
    require(Path.cwd() == ROOT, "run from the repository root")
    root, folder = args.migration.resolve(), args.out.resolve()
    record = root / "links.json"
    links = json.loads(record.read_bytes())
    for f in ("wrapper.o", "wrapper.h"):
        require(digest(root / f) == links["objects"][f], f + " differs from the migration run")
    data = (root / "inputs.txt").read_bytes()
    require(sha256(data) == links["inputs_sha256"], "expected the original test inputs")
    folder.mkdir(parents=True)
    builds = {}
    for label, _, cc in tools(args.extra_gcc):
        require(label + "_link" in links["proofs"], f"finish the {label} migration proof first")
        builds[label] = build(root, folder / label, label, cc, links["builds"][label], data)
    sources = {name: digest(HERE / "alignment" / name) for name in ("trace.c", "via.c", "client.c")}
    log = {"migration_sha256": digest(record), "sources": sources, "builds": builds}
    report = folder / "alignment.json"
    report.write_text(json.dumps(log, indent=2) + "\n")
    claim = folder / "alignment.hthr"
    claim.write_text(proof(builds))
    wire = claim.with_suffix(".k1")
    result = check(claim, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    log["proof"] = {**result, "certificate_sha256": digest(claim), "wire_sha256": digest(wire)}
    report.write_text(json.dumps(log, indent=2) + "\n")
    if args.controls:
        controls(folder / "controls", builds)
    bad = sum(trial["counts"][-1] for build in builds.values() for trial in build["trials"])
    print(bad, "misaligned arrays on the Heather route")
    require(not args.require_aligned or not bad, "Heather caller did not maintain stack alignment")
    print("Checked both forwarding paths through the observation store in", 2 * len(builds), "executables.")


if __name__ == "__main__":
    main()
