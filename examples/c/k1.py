"""Run the built Heather checker under the repository's resource limits."""

import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HEATHER = os.environ.get("HEATHER", "target/release/heather")
CACHE = "target/k1-cache"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def heather(*args, seconds=120, capture=False):
    return subprocess.run(["scripts/capped", HEATHER, *args], check=True, text=True,
                          env={**os.environ, "CPU_SECONDS": str(seconds)},
                          stdout=subprocess.PIPE if capture else None).stdout


def check(path, root=".", wire=None, seconds=120, arena_fuel=100_000_000):
    extra = ["--wire-out", wire] if wire else []
    data = json.loads(heather("check", "--root", root, "--cache", CACHE, "--json", *extra, path,
                              capture=True, seconds=seconds))
    require(data["axioms"] == 0, data)
    print(path.name, data["checked_decls"], "declarations, zero axioms", flush=True)
    report = {"declarations": data["checked_decls"], "axioms": data["axioms"]}
    if wire:
        replay = json.loads(heather("replay", "--arena", "--fuel", str(arena_fuel), "--json", wire,
                                    capture=True, seconds=seconds))
        require(not (replay["axioms"] or replay["unfinished"] or replay["dependent"]), replay)
        print("  arena replay", replay["entries"], "entries", flush=True)
        report["arena"] = {key: replay[key] for key in ("entries", "axioms", "unfinished", "dependent")}
    return report
