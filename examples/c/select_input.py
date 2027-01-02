"""Read each compiler's own expansion. Keep an exact copy of the object checked against it."""

from dataclasses import dataclass
from pathlib import Path
import tempfile

from compile_commands import Compilation, profile, Unsupported
import function_proof
import gcc_load
from k1 import require
import read
from record_build import BUILDS, command
from record_x86 import returning


@dataclass
class Pair:
    index: int
    key: str
    source: bytes
    expanded: bytes
    info: dict
    row: dict
    binary: bytes
    inputs: str
    definition: str

    @property
    def label(self):
        return f"Selection{self.index}"

    @property
    def bits(self):
        return self.info["result_bits"]

    @property
    def contract(self):
        return self.info["contract"]["name"]


def propose(path, name, key, opt, std, *, includes=(), sysroot=None, no_inline=False):
    """Both routes supply byte ranges and typedef lines to the same checked C reader."""
    target = BUILDS[key]
    flags = ["-" + opt]
    if no_inline:
        flags.append("-fno-inline")
    paths = ["-I" + str(d.resolve(strict=True)) for d in includes]
    if sysroot:
        paths.append("--sysroot=" + str(sysroot.resolve(strict=True)))
    cc = [*command(key), "-std=" + std, *flags]
    if target == "windows":
        cc.append("-ffreestanding")
    probe = [*cc, *paths, "-dM", "-E", "-x", "c", "-"]
    measured = profile(read.invoke(probe, b""))
    require(measured == (target, std), f"requested {target} {std}, measured {measured}")
    info = {"compiler": read.invoke([cc[0], "--version"]).decode().splitlines()[0], "probe": probe}
    if key.endswith("-gcc"):
        # Preserve line markers. The -aux-info catalogue identifies main-file definitions.
        cpp = [*cc, *paths, "-E", "-x", "c", str(path)]
        build = Compilation(Path.cwd(), 0, cc + paths + ["-c", str(path)], cpp, probe)
        expanded, detail, _ = gcc_load.selected(path, build, target, std, name, info)
        detail.update(mode="function", imports=[], dependencies={})
        bodies = None
    else:
        with tempfile.TemporaryFile() as dump:
            tree, expanded = read.translation_unit(path, target, std, flags + paths, receipt=info, dump=dump)
            reader = read.Reader(tree, target, type_source=expanded, digits=True)
            detail, bodies = read.program_proposal(reader, name, expanded)
        if detail["dependencies"]:
            raise Unsupported("expected a single comparison function without helper calls")
    info.update(detail)
    return cc, expanded, info, bodies


def prepare(index, key, path, name, proposed, folder, opt="O2", std="c17", existing=None,
            *, includes=(), sysroot=None, no_inline=False):
    """Compile the exact bytes just read. Never infer correctness from compiler identity."""
    path = path.resolve(strict=True)
    source = path.read_bytes()
    cc, expanded, info, bodies = propose(path, name, key, opt, std, includes=includes,
                                         sysroot=sysroot, no_inline=no_inline)
    require(source == path.read_bytes() and read.sha256(source) == info["source_sha256"],
            f"source changed during preprocessing: {path}")
    folder.mkdir()
    (folder / "source.c").write_bytes(source)
    (folder / "expanded.i").write_bytes(expanded)
    local = info.get("storage") == "static"
    dst = folder / "input.o"
    if existing is None:
        if local and not no_inline:
            if key.endswith("-gcc"):
                cc.append("-fkeep-inline-functions" if info.get("inline") else "-fkeep-static-functions")
            else:
                cc.append("-femit-all-decls")
        info["compile"] = [*cc, "-c", "-x", "cpp-output", "-", "-o", str(dst)]
        read.invoke(info["compile"], expanded)
    else:
        info["existing"] = str(existing.resolve(strict=True))
        dst.write_bytes(existing.read_bytes())
    row, binary = returning(dst, name, local)
    require(row["abi"] == ("sysv" if BUILDS[key] == "linux" else "windows"),
            f"wrong object ABI for {key}")
    require(len(row["lines"]) == 4 and row["features"] == ["cmov"],
            f"{name} needs a four-instruction register selection with CMOV and RET")
    # An inferred claim is a proposal. Both source and machine have to prove it.
    if proposed is None:
        op = row["lines"][2]["hint"].split()[0]
        if op in ("cmovb", "cmovbe"):
            proposed = "minimum"
        elif op in ("cmova", "cmovae"):
            proposed = "maximum"
        else:
            raise Unsupported(f"no extremum suggested by {op}")
    inputs, definition = function_proof.parts(info, expanded, BUILDS[key], proposed, bodies, revision=index)
    require(info["result_bits"] in (32, 64), "expected a 32- or 64-bit unsigned return")
    return Pair(index, key, source, expanded, info, row, binary, inputs, definition)
