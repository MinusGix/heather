#!/usr/bin/env python3
"""Check a short downstream client against the eight queue_detach.py proof pairs."""

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess

from k1 import ROOT, require, verify_replay
from lift_libuv import digest, save
from owner import prove
from owner_provider import timed


def conclusion(name):
    linux = name.startswith("Linux")
    args = "(first, second: Work::Linux::Policy)" if linux else ""
    a, b, policies = ("(first)", "(second)", "(first, second)") if linux else ("", "", "")
    return f"""import examples::c::detach::end;
import self::detach;

namespace C::Object::Detach::Observed::{name} {{
    theorem linked{args}: Agreement(sources, Before::version{a}, After::version{b}) {{
        both{policies}.agreement
    }}
}}
"""


def names():
    return ["".join(parts) for parts in product(["Linux", "Windows"], ["Gcc", "Clang"], ["Gcc", "Clang"])]


def inputs(src):
    path = src / "receipt.json"
    data = json.loads(path.read_bytes())
    require(data["status"] == "checked" and list(data["pairs"]) == names(), "incomplete queue pairs")
    for name, pair in data["pairs"].items():
        verify_replay(src / name, "detach", pair["proof"])
        require(pair["sites"]["theorem"] == f"C::Object::Detach::Observed::{name}::both", "changed namespace")
        for stem, entry in pair["imports"].items():
            require(stem.isidentifier() and digest(src / name / (stem + ".hthr")) == entry["sha256"],
                    f"{name} changed dependency {stem}")
    return digest(path), data


def copy(src, dest, pair):
    dest.mkdir()
    items = dict(pair["imports"], detach=pair["proof"])
    for stem, proof in items.items():
        path = dest / (stem + ".hthr")
        shutil.copyfile(src / path.name, path)
        require(digest(path) == proof["sha256"], f"changed {path.name}")
    return {k: v["sha256"] for k, v in items.items()}


def run(args):
    stamp, checked = inputs(args.pairs)
    args.out.mkdir()
    path = args.out / "receipt.json"
    record = dict(status="checking", inputs=stamp, pairs={})
    save(path, record)
    for name, pair in checked["pairs"].items():
        print(name, flush=True)
        dest = args.out / name
        dependencies = copy(args.pairs / name, dest, pair)
        proof = prove(dest, "agreement", conclusion(name))
        timing = timed(dest, args.rounds, proof, "agreement") if args.rounds else None
        record["pairs"][name] = dict(imports=dependencies, proof=proof, edit=timing)
        save(path, record)
    for name, result in record["pairs"].items():
        verify_replay(args.out / name, "agreement", result["proof"])
        for stem, expected in result["imports"].items():
            require(digest(args.out / name / (stem + ".hthr")) == expected, f"changed dependency {stem}")
    require(inputs(args.pairs)[0] == stamp, "changed queue proof inputs")
    record["status"] = "checked"
    save(path, record)
    print("Checked", path, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pairs", type=Path, help="trusted queue_detach.py results")
    cli.add_argument("--out", type=Path, required=True, help="a new directory under the checkout")
    cli.add_argument("--rounds", type=int, default=0, help="also measure warm checks of the conclusion")
    args = cli.parse_args()
    args.pairs = args.pairs.resolve()
    args.out = args.out.resolve()
    if Path.cwd() != ROOT or not args.out.is_relative_to(ROOT) or args.out.exists() or args.rounds < 0:
        cli.error("run at the checkout root with a fresh output directory and nonnegative count")
    try:
        run(args)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
