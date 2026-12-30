"""Select one POSIX C compilation and recover its preprocessing arguments.

Intentionally small. Never hand a command string or an arbitrary compiler option
to a shell or driver. As with a manual -E, use this on trusted projects only.
"""

import json
import os
from dataclasses import dataclass
from pathlib import Path
import re
import shlex
import shutil


DIALECTS = ("c99", "gnu99", "c11", "gnu11", "c17", "gnu17", "c23", "gnu23")
TARGET_FLAGS = ("--target=x86_64-pc-linux-gnu", "--target=x86_64-w64-windows-gnu")
# These options affect interpretation of the result of preprocessing.
# Keep them on both invocations. The reader still models only its own
# restricted arithmetic and memory accesses.
LANGUAGE_FLAGS = ("-fvisibility=hidden", "-fvisibility=default", "-ffreestanding", "-fno-builtin",
                  "-fno-strict-aliasing", "-fshort-enums", "-fwrapv", "-fno-strict-overflow")


class Unsupported(ValueError):
    """No interpretation in this fragment."""


def program(key, default):
    value = os.environ.get(key, default)
    path = shutil.which(value)
    if not path:
        raise ValueError(f"set {key} to an installed {default}")
    return os.path.abspath(path)


def compiler(name, cwd, driver):
    # Use an explicitly configured tool. The path and driver name can both
    # affect the default mode, resource directory and include search paths.
    found = shutil.which(name) if "/" not in name else str(cwd / name)
    if found and Path(found).is_absolute():
        choices = [driver] if driver else [os.environ.get("CLANG", "clang"), os.environ.get("GCC", "gcc"),
                                           os.environ.get("MINGW_CC", "x86_64-w64-mingw32-gcc")]
        for configured in choices:
            choice = shutil.which(configured)
            if choice and os.path.abspath(choice) == os.path.normpath(found):
                return os.path.abspath(choice)
    if driver:
        raise Unsupported(f"expected the configured driver {driver!r}, found {name!r}")
    raise Unsupported(f"set CLANG, GCC or MINGW_CC to select the recorded driver {name!r}, or supply a .i")


def arguments(row):
    if "arguments" in row:
        args = row["arguments"]
    else:
        cmd = row.get("command")
        if not isinstance(cmd, str) or any(c in cmd for c in "$`;&|<>\r\n"):
            raise Unsupported("expected plain POSIX compiler arguments")
        args = shlex.split(cmd)
    if not isinstance(args, list) or not args or not all(isinstance(a, str) and a for a in args):
        raise Unsupported("expected a nonempty compiler argument list")
    return args


def includes(cwd, option):
    # CMake's MinGW generator puts the include paths in a response file.
    # Limit this to plain -Idir items with optional POSIX quoting.
    path = (cwd / option[1:]).resolve()
    if not path.is_relative_to(cwd.resolve()) or path.suffix != ".rsp" or not path.is_file():
        raise Unsupported(f"expected a local include response file, got {option!r}")
    text = path.read_text()
    items = shlex.split(text)
    if "\\" in text or not items or not all(a.startswith("-I") and len(a) > 2 for a in items):
        raise Unsupported(f"expected only -I paths in {option!r}")
    return items


def preprocess(cwd, argv, source, driver):
    """Keep option order and source spelling. Strip object and dependency outputs."""
    cmd = [compiler(argv[0], cwd, driver), "-E"]
    mode = []
    inputs = []
    args = iter(argv[1:])
    for a in args:
        if a in ("-c", "-MD", "-MMD", "-MP"):
            continue
        if a in ("-o", "-MF", "-MT", "-MQ", "-I", "-D", "-U", "-isystem", "-iquote", "-include"):
            value = next(args, "")
            if not value or value.startswith(("@", "-")):
                raise Unsupported(f"expected a plain argument after {a}")
            if a not in ("-o", "-MF", "-MT", "-MQ"):
                cmd.extend([a, value])
        elif a.startswith("@"):
            cmd.extend(includes(cwd, a))
        elif (a.startswith("-std=") and a[5:] in DIALECTS) or a in TARGET_FLAGS or a.startswith("--sysroot="):
            mode.append(a)
            cmd.append(a)
        elif (a.startswith(("-D", "-U", "-I")) or re.fullmatch(r"-O([0-3gsz]|fast)?", a)
              or a in LANGUAGE_FLAGS
              or a in ("-g", "-Wall", "-Wextra", "-Werror", "-pedantic", "-pedantic-errors",
                       "-Wstrict-prototypes", "-Wno-unused-parameter", "-Wno-error=incompatible-pointer-types",
                       "-fpic", "-fPIC", "-fpie", "-fPIE", "-pthread", "-fsemantic-interposition")):
            cmd.append(a)
        elif not a.startswith("-") and (cwd / a).resolve() == source and a.endswith(".c"):
            inputs.append(a)
            cmd.append(a)
        else:
            raise Unsupported(f"unknown build argument {a!r}, supply a .i for this configuration")
    if len(inputs) != 1:
        raise Unsupported("expected the selected .c source exactly once")
    return cmd, [cmd[0], *mode, "-dM", "-E", "-x", "c", "-"]


@dataclass
class Compilation:
    directory: Path
    entry: int
    argv: list[str]
    cpp: list[str]
    probe: list[str]

    @property
    def language_flags(self):
        return [flag for flag in self.cpp if flag in LANGUAGE_FLAGS]

    @staticmethod
    def source(i, row):
        if not isinstance(row, dict) or not all(isinstance(row.get(k), str) for k in ("directory", "file")):
            raise Unsupported(f"invalid compilation database entry {i}")
        cwd = Path(row["directory"])
        if not cwd.is_absolute():
            raise Unsupported(f"expected an absolute directory at entry {i}")
        return (cwd / row["file"]).resolve()

    @classmethod
    def from_row(cls, i, row, *, driver=None):
        source = cls.source(i, row)
        cwd = Path(row["directory"])
        args = arguments(row)
        return cls(cwd, i, args, *preprocess(cwd, args, source, driver))

    @classmethod
    def select(cls, database, path, entry=None):
        source = path.resolve()
        rows = json.loads(database.read_bytes())
        if not isinstance(rows, list):
            raise Unsupported("expected a compilation database (JSON array)")
        matches = {}
        for i, row in enumerate(rows):
            if cls.source(i, row) == source and (entry is None or entry == i):
                matches[i] = row
        if len(matches) != 1:
            found = ", ".join(f"{i} ({row.get('output', row['file'])})" for i, row in matches.items())
            raise Unsupported("use --entry to choose a build from " + found if found
                              else "no matching compilation for this source and entry")
        (i, row), = matches.items()
        return cls.from_row(i, row)


def profile(data):
    """Measure even an implicit language default using the same driver."""
    macros = dict(re.findall(rb"^#define (\w+) (\S+)$", data, re.M))
    for key, value in [(b"__x86_64__", b"1"), (b"__CHAR_BIT__", b"8"), (b"__SIZEOF_POINTER__", b"8")]:
        if macros.get(key) != value:
            raise Unsupported("expected x86-64 and eight-bit bytes")
    if b"__linux__" in macros and macros.get(b"__SIZEOF_LONG__") == b"8":
        target = "linux"
    elif b"__MINGW64__" in macros and macros.get(b"__SIZEOF_LONG__") == b"4":
        target = "mingw"
    else:
        raise Unsupported("expected Linux LP64 or MinGW LLP64")
    version = {b"199901L": "99", b"201112L": "11", b"201710L": "17", b"202311L": "23"}
    level = macros.get(b"__STDC_VERSION__")
    if level not in version:
        raise Unsupported(f"unsupported __STDC_VERSION__ {level!r}")
    return target, ("c" if b"__STRICT_ANSI__" in macros else "gnu") + version[level]
