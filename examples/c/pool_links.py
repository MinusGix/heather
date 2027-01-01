"""Verify a thread pool function in original and edited links, including mixed builds."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from types import ModuleType
from typing import Callable

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from linked_image import Image
from pool_source import match_pairs
from owner import prove
from owner_clients import load
from owner_evidence import collect
from queue_detach import prepare
from rapid import slice_proof
from read import sha256

SIDES = {"Before": "original", "After": "changed"}


def function(pool, name, binding):
    link = pool["linked"]
    image = Path(link["image"])
    row = load(Path(pool["file"]), name, image, Path(link["map"]))
    require(row["object_sha256"] == pool["object_sha256"] and row["section"] == pool["section"]
            and all(row["linked"][k] == link[k] for k in ("sha256", "map_sha256", "image", "map"))
            and row["linked"]["address"] == Image(image, row["target"]).address(name)
            and row["binding"] == binding and (binding == "external" or row["features"] == [])
            and row["skip"] == 0 and row["length"] == row["bound"], f"wrong thread pool function {name}")
    return row


def report(rows):
    sites = {}
    for side, row in rows.items():
        link = row["linked"]
        require(not row["relocation"]["fields"] and sha256(bytes.fromhex(link["bytes"])) == row["bytes_sha256"],
                "expected a relocation-free local function")
        sites[side] = dict(image=link["sha256"], mapping=link["map_sha256"], entry=link["address"],
                           object=row["object_sha256"], start=row["start"], length=row["length"],
                           body=row["bytes_sha256"], instructions=len(row["lines"]))
    return sites


@dataclass(frozen=True)
class PoolFunction:
    symbol: str
    module: str
    inputs: Callable
    propose: Callable
    assembly: ModuleType
    controls: Callable
    binding: str = "local"
    sites: Callable = report
    path_roots: Callable | None = None

    def select(self, pair):
        return {side: function(pair["programs"][v]["pool"], self.symbol, self.binding) for side, v in SIDES.items()}

    def modules(self, name, build, item, rows):
        for side, version in SIDES.items():
            require(item["report"][version]["object"] == rows[side]["object_sha256"], "unmatched source")
        return {self.module: self.propose({build: item}), "objects": self.assembly.object_module(name, rows),
                "linked": self.assembly.machine(name, build, rows)}

    def validate(self, path, stamp, pairs, items, replay_paths=False):
        data = json.loads(path.read_bytes())
        require(data["clients"] == stamp and data["builds"] == {k: v["report"] for k, v in items.items()}
                and list(data["pairs"]) == [p["name"] for p in pairs], "different inputs")
        builds = match_pairs(pairs, items)
        for pair in pairs:
            name = pair["name"]
            entry = data["pairs"][name]
            folder = path.parent / name
            rows = self.select(pair)
            key = builds[name]
            require(entry["build"] == key and entry["sites"] == self.sites(rows), "different pool function")
            sources = self.modules(name, key, items[key], rows)
            require(set(entry["imports"]) == set(sources) - {"linked"}, "different module list")
            for k, text in sources.items():
                info = entry["proof"] if k == "linked" else entry["imports"][k]
                require(info["proposal_sha256"] == sha256(text.encode())
                        and info["sha256"] == digest(folder / (k + ".hthr")), f"changed {name} {k}")
            verify_replay(folder, "linked", entry["proof"])
            if replay_paths:
                paths = entry["paths"]
                require(paths["roots"] == self.path_roots(name, rows)
                        and paths["sha256"] == digest(folder / "linked" / "proof.k1")
                        and paths["arena"]["entries"] == paths["ref"]["entries"], "different path proof")
                for mode in ("arena", "ref"):
                    r = paths[mode]
                    require(r["mode"] == mode and r["entries"] > 0
                            and not any([r["axioms"], r["unfinished"], r["dependent"]]), f"incomplete {mode} path")
        return data

    def run(self, args):
        stamp, pairs = collect(args.clients)
        args.out.mkdir()
        items = self.inputs(args.clients, args.out)
        builds = match_pairs(pairs, items)
        path = args.out / "receipt.json"
        data = dict(status="checking", clients=stamp, builds={k: v["report"] for k, v in items.items()}, pairs={})
        save(path, data)
        for pair in pairs:
            name = pair["name"]
            print(name, flush=True)
            folder = args.out / name
            key = builds[name]
            rows = self.select(pair)
            sources = self.modules(name, key, items[key], rows)
            imports = prepare(folder, sources, main="linked")
            proof = prove(folder, "linked", sources["linked"])
            negative = self.controls(folder, name, key, rows) if args.controls else []
            data["pairs"][name] = dict(build=key, proof=proof, imports=imports, sites=self.sites(rows), negative=negative)
            if args.replay_paths:
                roots = self.path_roots(name, rows)
                paths = slice_proof(folder / "linked.hthr", folder / "linked.k1", roots, allow_partial=False)
                data["pairs"][name]["paths"] = paths
                print("  path replay in both kernels", paths["ref"]["entries"], "entries", flush=True)
            save(path, data)
        checked = self.validate(path, *collect(args.clients), items, args.replay_paths)
        checked["status"] = "checked"
        save(path, checked)
        print("Checked", path, flush=True)

    def main(self, description):
        cli = argparse.ArgumentParser(description=description)
        cli.add_argument("clients", type=Path, help="trusted owner_clients.py results")
        cli.add_argument("--out", type=Path, required=True)
        cli.add_argument("--controls", action="store_true")
        if self.path_roots:
            cli.add_argument("--replay-paths", action="store_true",
                             help="also extract the instruction paths and replay them in both kernels (needs proof_slice)")
        else:
            cli.set_defaults(replay_paths=False)
        args = cli.parse_args()
        args.out = args.out.resolve()
        args.clients = args.clients.resolve()
        if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists():
            cli.error("run at the checkout root with a fresh output directory")
        try:
            self.run(args)
        except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
            cli.exit(1, f"{exc}\n")
