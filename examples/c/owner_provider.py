#!/usr/bin/env python3
"""Continue the original and replacement callbacks in their actual links into the provider."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from field_checks import refuses
from k1 import ROOT, require, heather, verify_replay
from lift_libuv import digest, save
from owner import prove
import owner_evidence
import owner_linked
from owner_linked import SITE
import owner_setup
from read import sha256
from relay_inputs import collect, programs
from relay_proof import LOCK, guarded, imports, obj, tail

SIDES = dict(original="Before", changed="After")
UNLOCK = "uv_mutex_unlock"


def get_inputs(clients, experiment, *, include_unlock=False):
    """Use the host thread implementation in each callback's own executable."""
    client_hash, pairs = owner_evidence.collect(clients)
    wrapper_hash, wrappers = collect(experiment)
    source = {key: (data, r) for key, data, r in wrappers}
    observed = json.loads((clients / "receipt.json").read_bytes())
    require(digest(clients / "receipt.json") == client_hash, "client inputs changed")
    hosts = {}
    for build in observed["builds"]:
        plat, cc = build["platform"], build["compiler"]
        key = plat + "_" + cc
        _, r = source[key]
        require(r["inventory"] == build["inventory_sha256"], "lock from a different build")
        for pool in ("gcc", "clang"):
            hosts[plat.title() + cc.title() + pool.title()] = key
    require(set(hosts) == {p["name"] for p in pairs}, "wrong host/compiler matrix")
    for pair in pairs:
        data, r = source[hosts[pair["name"]]]
        definitions = r["source"]["functions"]
        path = Path(r["source"]["object"])
        pair.update(thread=data, definition=definitions[LOCK])
        requested = {"mutex": LOCK}
        if include_unlock:
            pair["release"] = definitions[UNLOCK]
            requested["unlock"] = UNLOCK
        for variant in SIDES:
            chosen = pair["programs"][variant]
            link = chosen["pool"]["linked"]
            bodies = programs(path, Path(link["image"]), Path(link["map"]), requested.values())
            for key, symbol in requested.items():
                rows = bodies[symbol]
                require(all(z["object_sha256"] == r["source"]["object_sha256"]
                            and z["linked"]["sha256"] == link["sha256"]
                            and z["linked"]["map_sha256"] == link["map_sha256"] for z in rows),
                        f"{symbol} has a mismatched thread object, image or link map")
                chosen[key] = rows
    return (client_hash, wrapper_hash), pairs


def namespace(name, side):
    return f"C::Object::Forward::Observed::{name}::{side}"


def library(pair, version, *, release=False):
    rows = pair["programs"][version]["unlock" if release else "mutex"]
    name = pair["name"]
    side = SIDES[version]
    ns = namespace(name, side) + ("::Unlock" if release else "")
    label = name + "_" + side + ("_Unlock" if release else "_Mutex")
    data, definition = pair["thread"], pair["release" if release else "definition"]
    if rows[0]["abi"] == "sysv":
        code = guarded(label, ns, rows, data, definition)
    else:
        row, = rows
        code = tail(label, ns, row, data, definition)
    return obj(label, rows) + "\n" + code


def attachment(pair, version):
    name, side = pair["name"], SIDES[version]
    ns = namespace(name, side)
    rows = pair["programs"][version]["mutex"]
    system = rows[0]["abi"] == "sysv"
    impl = f"Mutex::pthread({ns}::layout)" if system else f"Mutex::critical({ns}::route)"
    return f"""
namespace C::Object::Work::Observed::{name}::{side} {{
    fn mutex → Mutex {{ {impl} }}

    theorem selected: Bound(instance, {SITE}.lock, mutex, {ns}::Expanded::input, {ns}::definition) {{
        by c_mutex({ns}::transfer)
    }}
}}
"""


def extension(pair):
    name = pair["name"]
    old = namespace(name, "Before")
    source = f"Source::Owner::Measured::{name}"
    linux = pair["programs"]["original"]["pool"]["abi"] == "sysv"
    args = "(first, second: Linux::Policy)" if linux else ""
    a, b = ("(first)", "(second)") if linux else ("", "")
    study = "study(first, second)" if linux else "study"
    return f"""
namespace C::Object::Work::Observed::{name} {{
    theorem providers{args}: Extension({source}::source, {SITE}, {source}::measured,
        {source}::layout, Before::chain{a}, After::chain{b}, Before::mutex, After::mutex,
        {old}::Expanded::input, {old}::definition)
    {{
        Extension::mk({study}, Before::selected, After::selected)
    }}
}}
"""


def modules(pair):
    # The two independent clients have one small downstream consumer.
    # Rechecking a new binding should not re-elaborate the whole queue.
    rows = [z for side in pair["programs"].values() for z in side["mutex"]]
    locks = [imports(rows)] + [library(pair, version) for version in SIDES]
    heads = """import self::registration;
import self::locks;
import examples::c::tactic::mutex;
"""
    body = [heads] + [attachment(pair, version) for version in SIDES]
    return dict(registration=owner_setup.proposal([pair]), locks="\n".join(locks),
                providers="\n".join([*body, extension(pair)]))


def prepare(dest, pair):
    sources = modules(pair)
    dest.mkdir()
    records = {}
    for key in ("registration", "locks"):
        src = sources[key]
        path = dest / (key + ".hthr")
        path.write_text(src)
        heather("fmt", "--write", "--quiet", path, seconds=600)
        records[key] = dict(sha256=digest(path), proposal_sha256=sha256(src.encode()))
    return records, sources["providers"]


def controls(dest, pair):
    name = pair["name"]
    head = f"""import self::registration;
import self::locks;
import self::providers;
import examples::c::tactic::mutex;

namespace C::Object::Work::Observed::{name} {{
    fn off → Callback {{
        Before::instance with {{ route = Before::instance.route with {{ dest = Before::instance.route.dest + 1 }} }}
    }}
    fn last → Callback {{
        Before::instance with {{ frame = Before::instance.frame with {{ next = Before::instance.route.body.r.length }} }}
    }}
"""
    checks = []

    def alter(goal, *, arg="Before::instance", target="Before", lock=SITE + ".lock"):
        ns = namespace(name, target)
        checks.append((goal, f"""
    theorem {goal}: Bound({arg}, {lock}, {target}::mutex, {ns}::Expanded::input, {ns}::definition) {{
        by c_mutex({ns}::transfer)
    }}
"""))

    alter("wrong_name", lock='b"uv_mutex_unlock"')
    alter("interior", arg="off")
    alter("past_end", arg="last")
    old, new = [pair["programs"][v]["mutex"][0]["linked"]["address"] for v in SIDES]
    if old != new:
        alter("stale", arg="After::instance", target="Before")
    text = head + "".join(src for _, src in checks) + "}\n"
    goals = [g for g, _ in checks]
    refuses(dest / "negative.hthr", text, goals, "differs from C function", "differs from call destination",
            "no return site in callback", marker="c_mutex")
    print("  refused", *goals, flush=True)
    return goals


def timed(dest, rounds, proof, stem="providers"):
    """Recheck just the client. Compare an independently exported proof of the same text."""
    from rapid import session
    from statistics import median

    buf = dest / (stem + ".hthr")
    trial = session(buf, [buf] * (rounds + 1))
    entries = proof["arena"]["entries"]
    rows = trial.pop("buffers")
    require(all(trial["imports"] + r["slots"] == entries for r in rows), "inconsistent proof size")
    values = [row["microseconds"] for row in rows]
    trial.update(slots=rows[0]["slots"], first_us=values[0], times_us=values[1:], median_us=median(values[1:]))
    print(f"  {trial['imports']} imported entries, {trial['slots']} rechecked in {trial['median_us']/1000:.3f} ms median",
          flush=True)
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        files = Path(tmp) / "wires"
        export = session(buf, [buf], files)
        require(export["imports"] == trial["imports"] and digest(files / "1.k1") == proof["wire_sha256"],
                "edit produced a different proof")
    return trial


def report(pair):
    """Keep enough information to inspect a stale binding without inspecting the proof file."""
    sides = {}
    for version, data in pair["programs"].items():
        callback = owner_linked.report(data["pool"])
        rows = data["mutex"]
        address = rows[0]["linked"]["address"]
        require(address == callback["destination"], "lock not at the callback's call target")
        sites = [dict(name=row["name"], address=row["linked"]["address"], bytes_sha256=row["bytes_sha256"],
                      symbols=row["relocation"]["values"]) for row in rows]
        link = rows[0]["linked"]
        sides[version] = dict(image=link["sha256"], link_map=link["map_sha256"], callback=callback,
                              mutex=sites, object=rows[0]["object_sha256"])
    a, b = (sides[version]["callback"]["destination"] for version in SIDES)
    return dict(theorem=f"C::Object::Work::Observed::{pair['name']}::providers", offset_change=b - a,
                wrapper=pair["definition"], expansion=sha256(pair["thread"]), sides=sides)


def validate(path, stamp, pairs):
    """Read the receipt back. Check all three sources, the complete wire and the actual links."""
    record = json.loads(path.read_bytes())
    require([record["clients"], record["locks"]] == list(stamp), "input receipts changed")
    require(list(record["pairs"]) == [p["name"] for p in pairs], "different provider matrix")
    for pair in pairs:
        name = pair["name"]
        entry = record["pairs"][name]
        dest = path.parent / name
        require(entry["links"] == report(pair), f"{name} changed after replay")
        verify_replay(dest, "providers", entry["proof"])
        for key, src in modules(pair).items():
            file = dest / (key + ".hthr")
            expected = entry["proof"] if key == "providers" else entry["imports"][key]
            require(sha256(src.encode()) == expected["proposal_sha256"] and digest(file) == expected["sha256"],
                    f"changed proposal for {file}")
    return record


def run(args):
    stamp, pairs = get_inputs(args.clients, args.locks)
    args.out.mkdir()
    path = args.out / "receipt.json"
    record = dict(status="checking", clients=stamp[0], locks=stamp[1], pairs={})
    for pair in pairs:
        name = pair["name"]
        dest = args.out / name
        links = report(pair)
        print(name, "lock moved by", links["offset_change"], "bytes", flush=True)
        files, src = prepare(dest, pair)
        proof = prove(dest, "providers", src)
        entry = dict(links=links, imports=files, proof=proof)
        if args.controls:
            entry["negative"] = controls(dest, pair)
        if args.rounds:
            entry["edit"] = timed(dest, args.rounds, proof)
        record["pairs"][name] = entry
        save(path, record)
    checked = validate(path, *get_inputs(args.clients, args.locks))
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py output directory")
    cli.add_argument("locks", type=Path, help="trusted relay_inputs.py output directory from the same inventories")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--controls", action="store_true", help="also require rejection of altered bindings")
    cli.add_argument("--rounds", type=int, default=0, help="time repeated edits using proof_edit, then compare exports")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    args.locks = args.locks.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 0:
        cli.error("run at the checkout root with a fresh output directory and nonnegative count")
    try:
        run(args)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.SubprocessError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
