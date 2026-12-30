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


def after_parameters(text):
    """Consume one parenthesized list, including any function pointer parameters."""
    if not text.startswith(b"("):
        return None
    depth = 0
    for i, ch in enumerate(text):
        if ch == ord("("):
            depth += 1
        elif ch == ord(")"):
            depth -= 1
            if depth == 0:
                return text[i + 1:]
        elif ch in b"'\"":
            return None
    return None


def function_name(decl):
    """Recognize two GCC print forms. This says nothing about the types in them."""
    base = decl.find(b"(")
    if base < 1:
        return None
    tail = decl[base:]
    if tail.startswith(b"(*"):
        # extern int (*choose (int (*op) (int))) (int)
        head = re.match(rb"\(\*([A-Za-z_][A-Za-z_0-9]*) ", tail)
        if head:
            rest = after_parameters(tail[head.end():])
            if rest and rest.startswith(b") ") and after_parameters(rest[2:]) == b"":
                return head[1].decode()
    else:
        head = re.search(rb"\b([A-Za-z_][A-Za-z_0-9]*) $", decl[:base])
        if head and after_parameters(tail) == b"":
            return head[1].decode()
    return None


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
        name = function_name(decl)
        if not sep or not name:
            raise Unsupported(f"unrecognized GCC definition at line {int(number)}: {decl[:160]!r}")
        if name in names:
            raise Unsupported(f"duplicate GCC definition for {name}")
        names.add(name)
        yield {"function": name, "gcc": {"line": int(number), "style": style.decode(),
                                         "prototype": decl.decode()}}


def catalogue(path, job, target, std, receipt, check_clang, *, diagnostics=None):
    """Ask the recorded driver for the declarations. Optionally compare Clang on exactly those bytes."""
    if job.cl:
        raise Unsupported("clang-cl uses its own frontend and cannot supply GCC's -aux-info")
    driver, expanded = preprocess(path, target, std, (), receipt, job)
    with tempfile.TemporaryDirectory() as scratch:
        out = Path(scratch) / "functions.aux"
        warnings = [a for a in job.cpp if a.startswith(("-W", "-pedantic"))]
        command = [job.cpp[0], "-std=" + std, *job.language_flags, *warnings,
                   "-fsyntax-only", "-aux-info", str(out), "-x", "cpp-output", "-"]
        invoke(command, expanded, cwd=job.directory, diagnostics=diagnostics)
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
