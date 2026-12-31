#!/usr/bin/env python3
"""Run the additional checks on the same objects as libuv.py --prove, then join the evidence."""

import argparse
from pathlib import Path
import shlex
import subprocess
import sys

from k1 import HERE, ROOT, require


def run(script, *args):
    command = [sys.executable, str(HERE / script), *map(str, args)]
    print(shlex.join(command), flush=True)
    subprocess.run(command, check=True)


def collect(root, platform, source, out, sysroot=(), controls=()):
    """Use the original compilation databases, archives and objects. No second CMake build."""
    dest = out / platform
    builds = [root / cc for cc in ("gcc", "clang")]
    frames = dest / "frames"
    run("frame.py", *(b / "CMakeFiles/uv_a.dir" for b in builds), "--out", frames)
    for b in builds:
        run("flags.py", frames / "frames.json", b, "--out", dest / b.name, *controls)
    run("aggregate.py", source, "--" + platform, root, *sysroot, "--out", dest / "buffer", "--prove", *controls)
    updates(root, platform, source, out, sysroot, controls)


def updates(root, platform, source, out, sysroot=(), controls=()):
    dest = out / platform
    inventories = [root / cc / "extended/inventory.json" for cc in ("gcc", "clang")]
    run("updates.py", *inventories, "--out", dest / "updates", *controls)
    flags = ["--windows", *sysroot] if platform == "windows" else []
    run("update_clients.py", source, dest / "updates", "--out", dest / "timers", "--prove", *flags, *controls)
    run("due.py", "--gcc", inventories[0], "--clang", inventories[1], "--edit", "--clients", *sysroot,
        "--out", dest / "due", *controls)
    if platform == "linux":
        run("scalar.py", "--inventory", inventories[0], "--inventory", inventories[1], "--out", dest / "scalar")
        run("scalar_clients.py", dest / "scalar", "--libuv", source, "--out", dest / "integer_calls")
    if platform == "windows":
        run("dispatch.py", source, root, *sysroot, "--out", dest / "dispatch", *controls)


def report(roots, source, out, dest, show):
    options = ["--title", "libuv 1.52.1 · Function comparison", "--source-root", source, "--out", dest]
    for platform, root in roots:
        d = out / platform
        options += ["--pair", *(root / cc / "extended/inventory.json" for cc in ("gcc", "clang"))]
        options += ["--frames", d / "frames/frames.json", "--aggregate", d / "buffer/receipt.json"]
        options += ["--updates", d / "updates/receipt.json", "--due", d / "due/due.json"]
        if platform == "linux":
            options += ["--scalars", d / "scalar/receipt.json"]
        if platform == "windows":
            options += ["--dispatch", d / "dispatch/dispatch.json"]
        for cc in ("gcc", "clang"):
            options += ["--flags", d / cc / "receipt.json"]
    if show:
        options.append("--show-code")
    if len(roots) == 2:
        options += ["--error-profiles", out / "error_profiles/profiles.json"]
    run("report.py", *options)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("libuv", type=Path, help="trusted libuv 1.52.1 checkout")
    cli.add_argument("--linux", type=Path, help="trusted Linux output of libuv.py --prove")
    cli.add_argument("--windows", type=Path, help="trusted Windows output of libuv.py --prove")
    cli.add_argument("--sysroot", type=Path, help="x86_64-w64-mingw32 sysroot for Windows Clang")
    cli.add_argument("--out", required=True, type=Path, help="new directory for proofs and a report subdirectory")
    cli.add_argument("--show-code", action="store_true", help="include expanded C in the report")
    cli.add_argument("--controls", action="store_true", help="also test changed proof claims")
    cli.add_argument("--reuse", type=Path, help="only make the index, using additional proofs in this directory")
    opt = cli.parse_args()
    roots = [(k, d) for k, d in (("linux", opt.linux), ("windows", opt.windows)) if d]
    if not roots or Path.cwd() != ROOT:
        cli.error("run in the Heather root with --linux or --windows or both")
    if opt.reuse and (opt.controls or opt.sysroot):
        cli.error("--reuse makes a report without compiling clients or testing proof changes")
    if not opt.reuse and bool(opt.windows) != bool(opt.sysroot):
        cli.error("use --sysroot with the Windows build")
    try:
        for _, root in roots:
            for cc in ("gcc", "clang"):
                path = root / cc / "extended/inventory.json"
                require(path.is_file(), f"missing {path}, run libuv.py --prove first")
        if not opt.reuse:
            opt.out.mkdir(parents=True)
            controls = ["--controls"] if opt.controls else []
            for platform, root in roots:
                flags = ["--sysroot", opt.sysroot] if platform == "windows" else []
                collect(root, platform, opt.libuv, opt.out, flags, controls)
            if len(roots) == 2:
                run("error_profiles.py", opt.out / "linux", opt.out / "windows",
                    "--out", opt.out / "error_profiles")
                run("flag_clients.py", opt.libuv, "--sysroot", opt.sysroot,
                    "--linux", opt.out / "linux/gcc", opt.out / "linux/clang",
                    "--windows", opt.out / "windows/gcc", opt.out / "windows/clang",
                    "--out", opt.out / "clients", "--prove", *controls)
        report(roots, opt.libuv, opt.reuse or opt.out, opt.out / "report", opt.show_code)
    except (OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
