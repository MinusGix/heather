#!/usr/bin/env python3
"""Check the proofs on fresh exports with a source build of CompCert for x86_64-linux."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def mappings(cc):
    """Logical paths in a CompCert x86_64-linux build with bundled Flocq and MenhirLib."""
    load = []
    for name in "lib common x86_64 x86 backend cfrontend driver cparser export".split():
        load.extend(["-R", cc / name, "compcert." + name])
    return [*load, "-R", cc / "flocq", "Flocq", "-R", cc / "MenhirLib", "MenhirLib"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("compcert", type=Path, help="configured and built with -clightgen")
    cli.add_argument("--zlib", type=Path, help="also check the size functions, version string and three record operations in zlib 1.3.2")
    cli.add_argument("--libuv", type=Path, help="check both version functions and three data accessor pairs in libuv 1.52.1")
    cli.add_argument("--coqchk", action="store_true", help="recheck the .vo files and their dependencies")
    cli.add_argument("--cn", action="store_true", help="also verify copy_bytes with CN and compare the two exports")
    opt = cli.parse_args()
    cc = opt.compcert.resolve()
    load = mappings(cc)
    targets = {
        "Search": ROOT / "bench/programs/find_byte/find_byte.c",
        "Copy": ROOT / "bench/programs/copy_bytes/copy_bytes.c",
        "Linked": HERE.parent / "copy_find.c",
    }
    if opt.zlib:
        targets["Bound"] = (opt.zlib / "compress.c").resolve()
        targets["EndOfFile"] = (opt.zlib / "gzlib.c").resolve()
        targets["ZVersion"] = (opt.zlib / "zutil.c").resolve()
    if opt.libuv:
        targets["UVVersion"] = (opt.libuv / "src/version.c").resolve()
        targets["Accessors"] = (opt.libuv / "src/uv-data-getter-setters.c").resolve()

    (ROOT / "target").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        if opt.cn:
            from cn_copy import verify
            targets["Unchanged"] = verify(targets["Copy"], tmp)
        if opt.zlib or opt.libuv:
            shutil.copyfile(HERE / "StringResult.v", Path(tmp) / "StringResult.v")
            subprocess.run(["coqc", *load, "StringResult.v"], check=True, cwd=tmp)
        for proof, source in targets.items():
            print(proof, source, flush=True)
            # Use a valid Rocq module identifier for the hyphenated filename.
            generated = "access.v" if proof == "Accessors" else source.with_suffix(".v").name
            flags = ["-DHAVE_UNISTD_H=1"] if proof == "EndOfFile" else []
            if proof in ("UVVersion", "Accessors"):
                base = opt.libuv.resolve()
                flags = ["-D_FILE_OFFSET_BITS=64", "-D_GNU_SOURCE", "-D_LARGEFILE_SOURCE",
                         "-D_POSIX_C_SOURCE=200112", "-I" + str(base / "include"), "-I" + str(base / "src")]
            subprocess.run([cc / "clightgen", "-std=c18", "-normalize", "-I" + str(cc / "runtime/include"),
                            *flags, "-o", generated, source], check=True, cwd=tmp)
            shutil.copyfile(HERE / (proof + ".v"), Path(tmp) / (proof + ".v"))
            for file in (generated, proof + ".v"):
                subprocess.run(["coqc", *load, file], check=True, cwd=tmp)
        proofs = list(targets)
        for proof in ["ReadBack"] + (["Wrapper", "Position", "Boundary", "Buffer"] if opt.zlib else []):
            file = proof + ".v"
            shutil.copyfile(HERE / file, Path(tmp) / file)
            subprocess.run(["coqc", *load, file], check=True, cwd=tmp)
            proofs.append(proof)
        if opt.coqchk:
            subprocess.run(["coqchk", "-silent", *load, *proofs], check=True, cwd=tmp)


if __name__ == "__main__":
    main()
