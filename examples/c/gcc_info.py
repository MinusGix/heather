"""Read GCC's function catalogue from the actual expansion of a C file.

-aux-info describes names, declarations and locations. It supplies no
expression semantics or evidence about the instructions in an object.
"""

from pathlib import Path
import re
import subprocess
import tempfile

from compile_commands import Unsupported
from read import frontend_args, invoke, preprocess, sha256


def definitions(data, source, cwd):
    """Keep main-file definitions only. Refuse an unknown location or declarator format."""
    files = {}
    names = set()
    for line in data.splitlines():
        if line.startswith(b"/* compiled from: "):
            continue
        info = re.fullmatch(rb"/\* (.+):([0-9]+):([INO])([CF]) \*/ (.*)", line)
        if not info:
            raise Unsupported(f"unrecognized GCC -aux-info record {line[:120]!r}")
        path, number, style, kind, rest = info.groups()
        if kind != b"F":
            continue
        if path not in files:
            files[path] = (cwd / path.decode()).resolve()
        if files[path] != source:
            continue
        decl, sep, _ = rest.partition(b";")
        # A direct function declarator has the name followed by a parameter
        # list. Leave complex return declarators for a richer reader.
        before, opened, _ = decl.partition(b"(")
        match = re.search(rb"\b([A-Za-z_][A-Za-z_0-9]*) $", before)
        if not (opened and sep and match) or decl.startswith(before + b"(*"):
            raise Unsupported(f"unrecognized GCC definition at line {int(number)}: {decl[:160]!r}")
        name = match[1].decode()
        if name in names:
            raise Unsupported(f"duplicate GCC definition for {name}")
        names.add(name)
        yield {"function": name, "gcc": {"line": int(number), "style": style.decode(),
                                         "prototype": decl.decode()}}


def catalogue(path, job, target, std, receipt, check_clang):
    """Ask the recorded driver for the declarations. Optionally compare Clang on exactly those bytes."""
    driver, expanded = preprocess(path, target, std, (), receipt, job)
    with tempfile.TemporaryDirectory() as scratch:
        out = Path(scratch) / "functions.aux"
        diagnostics = [a for a in job.cpp if a.startswith(("-W", "-pedantic"))]
        command = [job.cpp[0], "-std=" + std, *job.language_flags, *diagnostics,
                   "-fsyntax-only", "-aux-info", str(out), "-x", "cpp-output", "-"]
        invoke(command, expanded, cwd=job.directory)
        data = out.read_bytes()
    receipt["gcc_info"] = {"command": command, "sha256": sha256(data)}
    receipt["definitions"] = list(definitions(data, path, job.directory))
    if check_clang:
        cmd = frontend_args(driver, dump=False)
        check = {"command": cmd, "version": invoke([driver[0], "--version"]).decode().splitlines()[0]}
        receipt["clang_check"] = check
        try:
            invoke(cmd, expanded)
            check["accepted"] = True
        except Unsupported as exc:
            check.update({"accepted": False, "diagnostic": str(exc)})
        except subprocess.TimeoutExpired as exc:
            check["timeout"] = str(exc)
    return expanded
