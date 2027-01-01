#!/usr/bin/env python3
"""Check the inlined queue transfer between real lock and unlock providers."""

import argparse
import json
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, heather, require, verify_replay
from lift_libuv import digest, save
from owner import prove
import owner_provider as provider
import queue_assembly as asm
import queue_callback
import queue_evidence
import queue_jobs
import queue_proof
from read import sha256
from relay_proof import imports

CLIENT = """import examples::c::detach::wrap;
import examples::c::tactic::release;
import self::callback;
import self::providers;
import self::unlocks;
import self::assembly;
"""


def callback_name(name, side):
    return f"Work::Observed::{name}::{side}"


def attach(pair, version):
    name = pair["name"]
    row = pair["programs"][version]["pool"]
    side = provider.SIDES[version]
    donor = provider.namespace(name, side) + "::Unlock"
    delta = asm.release_call(row)[-1]
    impl = (f"Work::Mutex::pthread({donor}::layout)" if row["abi"] == "sysv"
            else f"Work::Mutex::critical({donor}::route)")
    rules = "(rules: Work::Linux::Policy)" if row["abi"] == "sysv" else ""
    passed = "(rules)" if rules else ""
    state = callback_name(name, side)
    return f"""namespace C::Object::Detach::Observed::{name}::{side} {{
    fn release → Release {{ Release::mk(plan, Unlock::route, {delta}, {impl}) }}

    fn version{rules} → Version {{
        Version::mk({state}::chain{passed}, {state}::mutex, release)
    }}

    theorem selected: Linked({state}::instance, {provider.SITE}.reg.work, release,
            {donor}::Expanded::input, {donor}::definition) {{
        by c_release(transfer, {donor}::transfer)
    }}
}}
"""


def join(pair):
    name = pair["name"]
    owner = "Source::Owner::Measured::" + name
    library = "Source::Links::Queue::Observed"
    site = "Source::Links::Queue::Callback::Measured::" + name
    old = provider.namespace(name, "Before")
    linux = pair["programs"]["original"]["pool"]["abi"] == "sysv"
    args = "(first, second: Work::Linux::Policy)" if linux else ""
    a, b, policies = ("(first)", "(second)", "(first, second)") if linux else ("", "", "")
    return f"""namespace C::Object::Detach::Observed::{name} {{
    fn sources → SourceCode {{
        SourceCode::mk({site}::src, {provider.SITE}, {owner}::measured, {owner}::layout,
            {site}::part, {library}::lib, {library}::api, {site}::profile, {site}::inputs,
            Wrapper::mk({old}::Expanded::input, {old}::definition),
            Wrapper::mk({old}::Unlock::Expanded::input, {old}::Unlock::definition))
    }}

    theorem both{args}: Pair(sources, Before::version{a}, After::version{b}) {{
        assemble({site}::study, Work::Observed::{name}::providers{policies}, Before::selected, After::selected)
    }}
}}
"""


def modules(pair, builds, jobs):
    key = queue_callback.key_for(pair, jobs)
    sources = provider.modules(pair)
    rows = [r for side in pair["programs"].values() for r in side["unlock"]]
    bodies = [imports(rows)]
    code = [asm.IMPORTS]
    client = [CLIENT]
    for version, side in provider.SIDES.items():
        bodies.append(provider.library(pair, version, release=True))
        code.append(asm.program(pair["programs"][version]["pool"], pair["name"], side))
        client.append(attach(pair, version))
    client.append(join(pair))
    # registration already contains the selected owner definitions.
    callback = queue_callback.propose(builds, [pair], {key: jobs[key]})
    require(callback.count("import self::owner;") == 1, "expected a single owner module")
    sources.update(library=queue_proof.propose(builds),
                   callback=callback.replace("import self::owner;", "import self::registration;"),
                   unlocks="\n".join(bodies), assembly="\n".join(code), detach="\n".join(client))
    return sources


def inputs(queues, clients, locks):
    stamp, builds, bare = queue_evidence.collect(queues, clients)
    (owners, wrappers), pairs = provider.get_inputs(clients, locks, include_unlock=True)
    require([p["name"] for p in pairs] == [p["name"] for p in bare], "changed build matrix")
    for p, q in zip(pairs, bare):
        require(all(p[key] == q[key] for key in ("data", "layout"))
                and all(p["programs"][v]["pool"] == q["programs"][v]["pool"] for v in provider.SIDES),
                "changed callback or link")
    return dict(queues=stamp, clients=owners, locks=wrappers), builds, pairs


def prepare(dest, sources, main="detach"):
    dest.mkdir()
    records = {}
    for key, src in sources.items():
        if key != main:
            path = dest / (key + ".hthr")
            path.write_text(src)
            heather("fmt", "--write", "--quiet", path, seconds=600)
            records[key] = dict(sha256=digest(path), proposal_sha256=sha256(src.encode()))
    return records


def controls(dest, pair):
    """Reject changes to the short instructions, frame, call site and wrapper binding."""
    name = pair["name"]
    base = f"C::Object::Detach::Observed::{name}"
    head = CLIENT + "import self::detach;\n" + "\n".join(
        line for line in asm.IMPORTS.splitlines() if line not in CLIENT)
    tests, goals = [], []

    def deny(goal, claim):
        tests.append(f"    theorem {goal}: {claim} {{ Refl() }}")
        goals.append(goal)

    bindings = []
    for version, side in provider.SIDES.items():
        row = pair["programs"][version]["pool"]
        site, _, _, _, _ = asm.release_call(row)
        caller = callback_name(name, side)
        # Select the real access to first->prev. A proposal silently changed
        # to write the other lane must fail the instruction equality check.
        links, _ = asm.interval(row)
        z, = (z for z in links if z["hint"].startswith("mov") and ",0x8(%r" in z["hint"]
              and "(%rsp)" not in z["hint"])
        proposal = asm.normalize(z)
        require(proposal and "Asm::store" in proposal and ", 8)" in proposal, "expected a repair at byte eight")
        changed = proposal.replace(", 8)", ", 0)")
        raw = asm.literal(bytes.fromhex(z["bytes"]))
        deny(f"swapped_{side}", f"Lift::candidate({side}::features, {raw}).get(Triv).instr = {changed}")
        deny(f"interior_{side}", f"{side}::plan.stop = {site['offset'] + 1}")
        deny(f"after_push_{side}", f"{side}::plan.stop = {site['offset'] + 5}")
        deny(f"short_{side}", f"{caller}::frame.reserve = {32 if row['abi'] == 'windows' else 0}")
        deny(f"lock_{side}", f"{side}::Unlock::route.dest = {caller}::route.dest")
        # The exact wrapper body is available in both cases. It must match
        # the operation and the destination of the observed call.
        def select(label, ns, target):
            chosen = f"{side}::release with {{ release = {target} }}"
            tests.append(f"""    fn bad_{label} → Release {{ {chosen} }}
    theorem {label}: Linked({caller}::instance, {provider.SITE}.reg.work, bad_{label},
            {ns}::Expanded::input, {ns}::definition) {{
        by c_release({side}::transfer, {ns}::transfer)
    }}""")
            goals.append(label)
        select(f"acquire_{side}", provider.namespace(name, side), caller + "::mutex")
        before, after = [pair["programs"][v]["unlock"][0]["linked"]["address"] for v in provider.SIDES]
        other = "Before" if side == "After" else "After"
        if before != after:
            select(f"stale_{side}", provider.namespace(name, other) + "::Unlock", other + "::release.release")
            bindings.append("release entry differs from call destination")
    body = "\n".join(tests)
    wrong = head + f"\nnamespace {base} {{\n{body}\n}}\n"
    refuses(dest / "negative.hthr", wrong, goals, "wrong release function", *bindings, marker="c_release")
    print(f"  rejected {len(goals)} changes to stores, frame, call and wrapper", flush=True)
    return goals


def report(pair):
    record = provider.report(pair)
    old = record["sides"]["original"]
    new = record["sides"]["changed"]
    for version, info in record["sides"].items():
        item = pair["programs"][version]
        row, wrappers = item["pool"], item["unlock"]
        z, dest, sym, index, delta = asm.release_call(row)
        require(wrappers[0]["linked"]["address"] == dest, "unlock from another link")
        info.update(move=dict(start=asm.interval(row)[0][0]["offset"], stop=z["offset"],
                              initialization="vector" if asm.packed(row) else "scalar",
                              destination=dest, symbol=sym, field=index, delta=delta),
                    unlock=[dict(name=r["name"], address=r["linked"]["address"], bytes_sha256=r["bytes_sha256"],
                                 symbols=r["relocation"]["values"]) for r in wrappers])
    return dict(links=record, release=pair["release"], theorem=f"C::Object::Detach::Observed::{pair['name']}::both",
                offset_change=new["move"]["destination"] - old["move"]["destination"])


def validate(path, stamp, builds, pairs, jobs):
    """Check source identities, object evidence, proposals, files and replay receipts together."""
    r = json.loads(path.read_bytes())
    require(r["inputs"] == stamp and r["jobs"] == queue_callback.report(jobs), "changed source or layout")
    require(list(r["pairs"]) == [p["name"] for p in pairs], "changed host and pool pair list")
    for p in pairs:
        key = p["name"]
        dest = path.parent / key
        data = r["pairs"][key]
        require(data["sites"] == report(p), f"changed linked sites for {key}")
        verify_replay(dest, "detach", data["proof"])
        for stem, source in modules(p, builds, jobs).items():
            info = data["proof"] if stem == "detach" else data["imports"][stem]
            require(digest(dest / (stem + ".hthr")) == info["sha256"]
                    and sha256(source.encode()) == info["proposal_sha256"], f"{key} changed {stem}")
    return r


def run(args):
    stamp, builds, pairs = inputs(args.queues, args.clients, args.locks)
    args.out.mkdir()
    jobs = queue_jobs.extract(args.clients, builds, args.out)
    path = args.out / "receipt.json"
    record = dict(status="checking", inputs=stamp, jobs=queue_callback.report(jobs), pairs={})
    save(path, record)
    for p in pairs:
        key = p["name"]
        dest = args.out / key
        print(key, flush=True)
        sources = modules(p, builds, jobs)
        dependencies = prepare(dest, sources)
        proof = prove(dest, "detach", sources["detach"])
        rejected = controls(dest, p) if args.controls else []
        timing = provider.timed(dest, args.rounds, proof, "detach") if args.rounds else None
        record["pairs"][key] = dict(sites=report(p), imports=dependencies, proof=proof, negative=rejected, edit=timing)
        save(path, record)
    checked = validate(path, *inputs(args.queues, args.clients, args.locks), jobs)
    checked["status"] = "checked"
    save(path, checked)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("queues", type=Path, help="trusted queue_inputs.py results")
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("locks", type=Path, help="trusted relay_inputs.py results")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--rounds", type=int, default=0, help="warm checks of each small composition proof")
    cli.add_argument("--controls", action="store_true", help="also check rejection of altered claims")
    args = cli.parse_args()
    for k in ("queues", "clients", "locks", "out"):
        setattr(args, k, getattr(args, k).resolve())
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 0:
        cli.error("run at the checkout root with a fresh output directory and nonnegative count")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
