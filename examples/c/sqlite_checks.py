"""Check that small source and machine edits do not inherit SQLite's frame proof."""

import argparse
from pathlib import Path
import subprocess

from field_checks import refuses
from k1 import ROOT, check, require
from sqlite import module
from sqlite_report import load


def controls(folder, out):
    out.mkdir(parents=True)
    rows = [row for row, _ in load(folder, "linux") if row["mode"] == "default"]
    body = module(rows, folder)
    path = out / "actual.hthr"
    path.write_text(body)
    check(path, wire=out / "actual.k1", seconds=1200, arena_fuel=2_000_000_000)
    # Keep the first claim only, to require an error in the intended theorem.
    tag = "linux_default_gcc"
    entry = body[:body.index(f"    theorem {tag}_all:")] + "}\n"
    source = body[:body.index(f"    theorem {tag}_entry:")] + "}\n"
    for name, old, new in (("count", "memcpy(p,&x,4)", "memcpy(p,&x,3)"),
                           ("index", "aFrame[4]", "aFrame[3]"),
                           ("shift", "v>>24", "v>>16")):
        # Each compiler contributes one copy of the same two call sites.
        require(source.count(old) == (2 if name == "index" else 1), f"unexpected mutation site {old}")
        refuses(out / (name + ".hthr"), source.replace(old, new, 1), tag + "_source", marker="selected")
        print(f"Rejected change to {name} at the source claim.", flush=True)
    # Change bswap esi into bswap edx. Both decode as x86 instructions.
    require(entry.count(r"\x0f\xce") == 1, "unexpected swaps")
    refuses(out / "register.hthr", entry.replace(r"\x0f\xce", r"\x0f\xca"), tag + "_entry")
    print("Rejected register change at the instruction claim.", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("linux", type=Path, help="fresh Linux sqlite.py --prove output")
    cli.add_argument("--out", type=Path, required=True)
    opt = cli.parse_args()
    if Path.cwd() != ROOT:
        cli.error("run from the Heather repository root")
    try:
        controls(opt.linux, opt.out)
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as error:
        cli.error(str(error))


if __name__ == "__main__":
    main()
