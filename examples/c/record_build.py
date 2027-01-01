"""Build the two exact inputs or load existing objects for record_edits."""

import os
from pathlib import Path

from k1 import require
from read import TARGETS, invoke, sha256
import record_object

BUILDS = {"linux-gcc": "linux", "linux-clang": "linux", "mingw-gcc": "mingw",
          "mingw-clang": "mingw", "clang-msvc": "windows"}


def options(cli):
    cli.add_argument("--compile", action="append", choices=["all", *BUILDS], default=[],
                     help="compile both inputs with a toolchain (repeatable, all respects --model)")
    cli.add_argument("--object", action="append", type=Path, default=[],
                     help="check an existing ELF or COFF object against both inputs (repeatable)")
    cli.add_argument("--opt", choices=["O1", "O2", "O3", "Os"], default="O2",
                     help="optimization level for --compile")


def command(build):
    if build == "linux-gcc":
        return [os.environ.get("GCC", "gcc")]
    if build == "mingw-gcc":
        return [os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc")]
    return [os.environ.get("CLANG", "clang"), "--target=" + TARGETS[BUILDS[build]]]


def selected(keys, models):
    available = [k for k, t in BUILDS.items() if ("lp64" if t == "linux" else "llp64") in models]
    require(len(keys) == len(set(keys)), "repeated compiler")
    if "all" in keys:
        require(keys == ["all"], "give --compile all on its own")
        return available
    require(set(keys) <= set(available), f"select a compiler for the data model from {available}")
    return keys


def retained(header):
    """Keep a local definition addressable without editing its text or body."""
    if not header.local:
        return b""
    name = header.name.encode("ascii")
    return b"\nvoid (*const record_keep_" + name + b")" + header.arguments + b" = " + name + b";\n"


def jobs(args, data, header, models):
    for key in selected(args.compile, models):
        cc = command(key)
        compiler = invoke([cc[0], "--version"]).decode().splitlines()[0]
        for side, raw in data.items():
            path = args.out / f"{key}-{side}.o"
            argv = [*cc, "-std=c17", "-pedantic-errors", "-" + args.opt, "-c", "-x", "c", "-", "-o", str(path)]
            suffix = retained(header)
            invoke(argv, raw + suffix)
            yield path, dict(build=key, compiler=compiler, command=argv, stdin=side,
                             suffix=suffix.decode("ascii"), input_sha256=sha256(raw + suffix))
    for path in args.object:
        yield path, dict(build="existing")


def prepare(args, data, header, models):
    samples, objects = [], []
    for i, (path, origin) in enumerate(jobs(args, data, header, models)):
        source = "new" if origin.get("stdin") == "after" else "old"
        s = record_object.sample(i, path, header, models, source)
        if origin["build"] in BUILDS:
            target = BUILDS[origin["build"]]
            require(s.model == ("lp64" if target == "linux" else "llp64"), "unexpected output target")
        print(f"  {s.label} {path} {s.model} {s.row['length']} bytes, {len(s.ops)} updates", flush=True)
        samples.append(s)
        objects.append(dict(**origin, label=s.label, path=str(path), model=s.model, symbol=s.row,
                            order=s.order, indexed_decode=s.readers, directory_read=bool(s.directory),
                            path_roots=s.roots))
    return samples, objects


def unchanged(samples, objects):
    for s, item in zip(samples, objects, strict=True):
        require(sha256(Path(item["path"]).read_bytes()) == s.row["object_sha256"],
                f"object changed during proof of {s.label}")
