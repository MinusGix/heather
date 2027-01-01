#!/usr/bin/env python3
"""Check the full public return in all original and recompiled job orderings."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, require
from lift_libuv import digest
from pool_links import PoolFunction, function
import finish_links
import order_assembly as asm
import post_inputs
import publish_assembly as publish
import publish_links
import submit_edits as edits
import submit_relink


def sites(rows):
    report = finish_links.sites(rows)
    for side, row in rows.items():
        report[side]["stores"] = asm.received(publish.parts(row))
    return report


def control_text(name, build, rows):
    parts = ["import examples::c::post::revision;\nimport self::linked;"]
    tests = []
    labels = list(rows)
    for side, other in zip(labels, labels[1:] + labels[:1], strict=True):
        text, code, _ = asm.spec(build, side)
        wrong = f"C::Object::Submit::Observed::{name}::{other}::certificate.edit"
        key = "wrong_plan_" + side
        parts.append(f"""namespace C::Object::Submit::Observed::{name}::{side} {{
    theorem {key}: Revision(pool, leave, cond, {text}, {code}) {{
        Revision::mk(decision, exit, {wrong})
    }}
}}""")
        tests.append(key)
    return "\n".join(parts) + "\n", tests


def controls(folder, name, build, rows):
    negative = publish_links.controls(folder, name, build, rows)
    text, tests = control_text(name, build, rows)
    errors = refuses(folder / "wrong.hthr", text, tests, "expected: C::Source::Submit::Edit(",
                     marker="type mismatch")
    require(errors == ["type mismatch"] * len(tests), "unexpected edit error")
    print("  rejected", len(tests), "mismatched source certificates", flush=True)
    return negative + tests


@dataclass(frozen=True, kw_only=True)
class Revisions(PoolFunction):
    links: Path
    groups: dict
    objects: dict
    clients: Path
    source: Path
    stamp: str
    before: str

    def validate(self, path, stamp, pairs, items, replay_paths=False):
        data = super().validate(path, stamp, pairs, items, replay_paths)
        require(digest(self.links / "receipt.json") == self.before
                and submit_relink.source(self.clients, self.source)[0] == self.stamp, "input receipts changed")
        return dict(data, source=self.stamp, links=self.before)

    def select(self, pair):
        group = self.groups[pair["name"]]
        target, host, pool = (group[k] for k in ("target", "host", "pool"))
        require(target in ("linux", "windows") and {host, pool} <= {"gcc", "clang"}
                and pair["name"] == target.title() + host.title() + pool.title(), "wrong build pair")
        objects = self.objects[target + "_" + pool]
        require(objects.keys() == group["variants"].keys(), "missing variants")
        rows = {}
        for label, obj in objects.items():
            path = self.links / target / host / (pool + "-" + label + ".json")
            saved = json.loads(path.read_bytes())
            row = function(saved, self.symbol, self.binding)
            require(row == saved and submit_relink.summary(row, obj) == group["variants"][label],
                    f"changed link for {label}")
            rows[label] = row
        require(rows["original"] == function(pair["programs"]["original"]["pool"], self.symbol, self.binding),
                "wrong control image")
        return rows

    def modules(self, name, build, item, rows):
        require(self.groups[name]["build"] == build, "wrong source group")
        parts = item["parts"]
        for label, edit in edits.changes(parts["enqueue"]).items():
            # The same translation unit must also supply every post and queue definition.
            data = self.objects[build][label].with_suffix(".i").read_bytes()
            actual = {k: data[slice(*span)] for k, span in post_inputs.select(data).items()}
            require(actual == dict(parts, enqueue=edit), "changed source outside the helper")
        return {self.module: self.propose({build: item}), "objects": self.assembly.object_module(name, rows),
                "linked": self.assembly.machine(name, build, rows)}


def inputs(args):
    path = args.links / "receipt.json"
    before = digest(path)
    report = json.loads(path.read_bytes())
    stamp, _, _, objects, originals = submit_relink.source(args.clients, args.source)
    require(report["status"] == "linked" and report["source"] == stamp
            and report["pairs"].keys() == originals.keys(), "mismatched build receipts")
    return Revisions(submit_relink.ENTRY, "post", post_inputs.collect, asm.propose, asm,
                     controls, binding="external", sites=sites,
                     path_roots=finish_links.path_roots, links=args.links, groups=report["pairs"], objects=objects,
                     clients=args.clients, source=args.source, stamp=stamp, before=before)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
    cli.add_argument("source", type=Path, help="trusted submit_edits.py results")
    cli.add_argument("links", type=Path, help="trusted submit_relink.py results")
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--replay-paths", action="store_true",
                     help="also replay each order's local machine paths in both kernels (needs proof_slice)")
    args = cli.parse_args()
    args.out = args.out.resolve()
    args.clients = args.clients.resolve()
    args.source = args.source.resolve()
    args.links = args.links.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
        cli.error("run at the checkout root with a fresh output directory")
    try:
        inputs(args).run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
