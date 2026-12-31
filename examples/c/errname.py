#!/usr/bin/env python3
"""Check a replacement inside libuv's public error-name caller on every available ABI."""

import argparse
import json
from pathlib import Path

import errname_checks as audit
import errname_clients as clients
import errname_cover as cover
import errname_default as fallback
import errname_header as entry
import errname_link as links
import errname_object as mapped
import errname_proof as proof
import errname_refuse as refuse
import errname_tables as tables
from flag_clients import digest
from k1 import ROOT, require, verify_replay
from read import sha256


def certificates(record, providers):
    yield "names", proof.proposal(record["callers"], providers)
    for key, module in (("routes", links), ("arms", cover), ("tables", tables), ("entry", entry)):
        yield key, module.proposal(record["links"], providers)
    yield "miss", fallback.misses(record["links"])
    yield "printer", fallback.proposal(record["links"], providers)
    if record.get("mapped"):
        inputs = mapped.inputs(record)
        require(record.setdefault("intervals", inputs) == inputs, "changed object or address evidence")
        yield "installed", mapped.proposal(record["links"], providers, inputs)


def run(opt, providers):
    opt.out.mkdir(parents=True)
    path = opt.out / "receipt.json"
    inputs = opt.strings / "receipt.json"
    record = dict(status="unchecked", strings=str(inputs), strings_sha256=digest(inputs))
    if opt.mapped:
        record["mapped"] = True

    def save():
        path.write_text(json.dumps(record, indent=2) + "\n")

    save()
    clients.run(providers, opt.out, opt.sysroot, record)
    record["sites"] = audit.confirm(record, providers)
    rows = record["callers"]
    record["comparison"] = audit.compare(rows)
    save()
    for key, text in certificates(record, providers):
        record[key] = proof.prove(opt.out, key, text)
        save()
    if opt.controls:
        for i, row in enumerate(rows):
            if row["driver"] == "gcc":
                platform = "windows" if row["profile"] == "mingw" else "linux"
                folder = opt.out / platform / "controls"
                row["refused"] = audit.controls(folder, row)
                row["refused_arms"] = refuse.arms(folder, record["links"], platform)
                row["refused_dispatch"] = refuse.dispatch(folder, record["links"], platform)
                if opt.mapped:
                    row["refused_placement"] = refuse.installed(folder, record, i)

    current = clients.providers(opt.strings)
    require(digest(inputs) == record["strings_sha256"] and current == providers, "different provider inputs")
    require(audit.confirm(record, current) == record["sites"], "changed call sites")
    for key, text in certificates(record, current):
        require(sha256(text.encode()) == record[key]["proposal_sha256"], "changed proposal")
        verify_replay(opt.out, key, record[key])
    record["status"] = "checked"
    save()
    calls = sum(link["calls"] for link in record["links"])
    print(len(rows), "callers,", len(record["links"]), "links,", calls, "calls,",
          record["sites"], "original copy sites", flush=True)
    if opt.mapped:
        print(len(record["intervals"]), "complete mapped intervals,",
              sum(len(r["relocation"]["fields"]) for r in record["intervals"]), "relocation fields", flush=True)
    if record["comparison"]:
        print(len(record["comparison"]["shared"]), "shared numbers,",
              len(record["comparison"]["by_name"]), "corresponding names", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("strings", type=Path, help="trusted checked output of strings.py with build trees in place")
    cli.add_argument("--sysroot", type=Path, help="MinGW sysroot for Windows Clang")
    cli.add_argument("--out", type=Path, required=True, help="fresh directory under the checkout")
    cli.add_argument("--controls", action="store_true", help="require rejection of edits to the caller")
    cli.add_argument("--mapped", action="store_true", help="also check all original callers against GNU ld maps")
    opt = cli.parse_args()
    opt.strings = opt.strings.resolve()
    opt.out = opt.out.resolve()
    if Path.cwd() != ROOT or opt.out.exists() or not opt.out.is_relative_to(ROOT):
        cli.error("run from the Heather root with a new output directory in this tree")
    providers = clients.providers(opt.strings)
    if any(r["profile"] == "mingw" for r in providers) != bool(opt.sysroot):
        cli.error("pass --sysroot exactly when the copy proofs include Windows")
    run(opt, providers)


if __name__ == "__main__":
    main()
