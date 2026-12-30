"""Check that a real, linked Windows enum proof rejects individual changes."""

import argparse
import json
from pathlib import Path
import subprocess

from enum_interface import GETTER, load
from enum_proofs import terms
from field_checks import refuses
import follow
from k1 import ROOT, check, require
from read import sha256


def controls(directory, out):
    out.mkdir(parents=True)
    folder = directory / "proofs"
    receipt = json.loads((folder / "receipt.json").read_bytes())
    require(sha256((folder / "clients.hthr").read_bytes()) == receipt["source_sha256"], "stale proof file")
    client, = [c for c in receipt["clients"] if (c["mode"], c["compiler"], c["getter"], c["name"]) ==
               ("default", "clang_gnu", "gcc", "above")]
    profile = client["measurement"]
    parts, record = load(profile)
    require(record == client["source"], "stale source selection")
    link = client["link"]
    require(sha256(Path(link["image"]).read_bytes()) == link["sha256"], "stale client executable")
    proof = follow.load(Path(client["entry"]["inventory"]), GETTER, "Library")
    require(proof[3] == client["entry"], "different getter")
    prefix = "import examples::c::enums::contrast;\n" + follow.IMPORTS + proof[0]
    client = terms("Observed", parts, "above", profile["profile"], link, "Library", proof)
    original = out / "actual.hthr"
    original.write_text(prefix + client)
    check(original, wire=out / "actual.k1", seconds=1200, arena_fuel=3_000_000_000)
    # Keep just the declaration we expect to fail and its prerequisites.
    # A rejection from an unrelated theorem or a timeout is a failed test.
    certificate = client[:client.index("    theorem tag:")] + "}\n"
    tag = client[:client.index("    theorem constant:")] + "}\n"
    address = str(link["getter"]["address"])
    tests = [
        ("condition", certificate, r"\x0f\x97\xc1", r"\x0f\x9f\xc1", "linked"),
        ("type", certificate, "Compatible::unsigned_int", "Compatible::signed_int", "linked"),
        ("cast", certificate, "return uv_handle_get_type", "return (int)uv_handle_get_type", "linked"),
        ("destination", certificate, address, str(int(address) + 1), "linked"),
        ("order", tag, "UV_TCP, UV_TIMER", "UV_TIMER, UV_TCP", "tag"),
    ]
    for name, src, old, new, goal in tests:
        require(src.count(old) == 1, f"expected exactly one {old} in the client")
        refuses(out / (name + ".hthr"), prefix + src.replace(old, new), goal)
        print(f"Rejected change to {name} at {goal}.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("windows", type=Path, help="enums.py --windows --target-pair --prove output")
    cli.add_argument("--out", type=Path, required=True, help="new directory")
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        controls(opt.windows.resolve(), opt.out.resolve())
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
