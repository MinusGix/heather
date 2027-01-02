"""Build the exact inputs or load existing objects for record_edits."""

import os
from pathlib import Path

from k1 import require
from read import TARGETS, invoke, sha256
import record_access
import record_object
from record_proof import PREFIX

BUILDS = {"linux-gcc": "linux", "linux-clang": "linux", "mingw-gcc": "mingw",
          "mingw-clang": "mingw", "clang-msvc": "windows"}


def compiler_options(cli):
    cli.add_argument("--compile", action="append", choices=["all", *BUILDS], default=[],
                     help="compile both inputs with a toolchain (repeatable, all respects --model)")
    cli.add_argument("--opt", choices=["O1", "O2", "O3", "Os"], default="O2",
                     help="optimization level for --compile")


def options(cli):
    compiler_options(cli)
    cli.add_argument("--object", action="append", type=Path, default=[],
                     help="check an existing ELF or COFF object against both inputs (repeatable)")
    cli.add_argument("--require-both", action="store_true",
                     help="require both kernels to check the complete certificates for every object")


def command(build):
    if build == "linux-gcc":
        return [os.environ.get("GCC", "gcc")]
    if build == "mingw-gcc":
        return [os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc")]
    argv = [os.environ.get("CLANG", "clang"), "--target=" + TARGETS[BUILDS[build]]]
    if build == "clang-msvc":
        # The timestamp for link.exe /incremental changes the certified COFF bytes on every build.
        argv.append("-mno-incremental-linker-compatible")
    return argv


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


def prepare(args, data, header, models, *, namespace=PREFIX, start=0):
    require(not args.require_both or args.compile or args.object, "--require-both needs --compile or --object")
    samples, objects = [], []
    for i, (path, origin) in enumerate(jobs(args, data, header, models), start):
        source = "new" if origin.get("stdin") == "after" else "old"
        s = record_object.sample(i, path, header, models, source, paired="after" in data, namespace=namespace)
        if origin["build"] in BUILDS:
            target = BUILDS[origin["build"]]
            require(s.model == ("lp64" if target == "linux" else "llp64"), "unexpected output target")
        if args.require_both:
            require(s.readers, f"{path} needs an instruction reader for complete reference replay")
            require(s.directory, f"{path} needs a directory reader for complete reference replay")
        coverage = "both kernels" if s.readers and s.directory else "arena only"
        print(f"  {s.label} {path} {s.model} {s.row['length']} bytes, {len(s.ops)} updates, "
              f"full certificates in {coverage}", flush=True)
        samples.append(s)
        objects.append(dict(**origin, label=s.label, path=str(path), model=s.model, symbol=s.row,
                            order=s.order, indexed_decode=s.readers, directory_read=bool(s.directory),
                            accesses=record_access.trace(s), path_roots=s.roots))
    return samples, objects


def unchanged(samples, objects):
    for s, item in zip(samples, objects, strict=True):
        require(sha256(Path(item["path"]).read_bytes()) == s.row["object_sha256"],
                f"object changed during proof of {s.label}")
