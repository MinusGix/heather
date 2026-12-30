"""Compile an unchanged SQLite amalgamation, run the client and retain its exact inputs."""

import json
from pathlib import Path
import re
import subprocess
import tempfile

import audit
from compile_commands import program
from k1 import HERE, require
from read import clang_command, frontend_args, sha256


# sqlite3/ in libsqlite3-sys 0.41.0. The build does not execute Cargo,
# build.rs or third-party scripts. The compiler, headers and Wine are trusted.
PIN = {
    "sqlite3.c": "d16663a4682aed21b2e595c68d94758b94c1efba655636093cf18f12b4c1df5a",
    "sqlite3.h": "40f64c4288bb9ec835d5f8926bfcbb610e715af625d4041a4d82beaaa3945ed6",
}

# The common bundled definitions from build.rs, plus HAVE_LOCALTIME_R on Linux.
BUNDLE = """
SQLITE_CORE SQLITE_DEFAULT_FOREIGN_KEYS=1 SQLITE_ENABLE_API_ARMOR
SQLITE_ENABLE_COLUMN_METADATA SQLITE_ENABLE_DBSTAT_VTAB SQLITE_ENABLE_FTS3
SQLITE_ENABLE_FTS3_PARENTHESIS SQLITE_ENABLE_FTS5 SQLITE_ENABLE_JSON1
SQLITE_ENABLE_LOAD_EXTENSION=1 SQLITE_ENABLE_RTREE SQLITE_ENABLE_STAT4
SQLITE_SOUNDEX SQLITE_THREADSAFE=1 SQLITE_USE_URI HAVE_USLEEP=1 HAVE_ISNAN
_POSIX_THREAD_SAFE_FUNCTIONS
""".split()


def verify_source(source):
    for name, expected in PIN.items():
        require(sha256((source / name).read_bytes()) == expected, f"expected SQLite 3.55.0 {name}")


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def syntax(folder, name, cmd, data, *, mandatory=True):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=150)
    log = folder / (name + ".log")
    log.write_bytes(p.stderr)
    if p.returncode and (mandatory or p.returncode < 0):
        raise ValueError(f"failed {name}, see {log}")
    return {"command": cmd, "input_sha256": sha256(data), "accepted": p.returncode == 0,
            "diagnostics": log.name, "diagnostics_sha256": sha256(p.stderr),
            "warnings": p.stderr.count(b"warning:"), "errors": p.stderr.count(b"error:")}


def inspect(folder, database, gcc, driver):
    # The native compiler supplies types, layout and call signatures.
    # Keep Clang's optional cross-read separate from a GCC definition.
    unit, = audit.inventory(database, folder.parent.name + "-" + folder.name,
                            gcc_info=gcc, check_clang=gcc, build_warnings=not gcc)
    audit.report(folder / "audit", [unit])
    for field in ("unparsed", "unavailable"):
        if field in unit:
            raise ValueError(unit[field])
    require(unit["std"] == "gnu17", "use the tested GNU17 configuration")
    expanded = subprocess.check_output(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(expanded) == unit["input_sha256"], "preprocessor input changed")
    (folder / "unit.i").write_bytes(expanded)
    probe = expanded + b"\n" + (HERE / "sqlite_probe.inc").read_bytes()
    cmd = [*driver, "-std=" + unit["std"], "-fsyntax-only", "-x", "cpp-output", "-"]
    report = {"probe": syntax(folder, "layout", cmd, probe)}
    if gcc:
        cmd = frontend_args(clang_command(unit["profile"], unit["std"]), dump=False, warnings=())
        report["cross"] = syntax(folder, "cross", cmd, expanded, mandatory=False)
        report["strict"] = unit["clang_check"]["accepted"]
    else:
        report["warnings"] = unit["parse_diagnostics"].count("warning:")
    return unit, expanded, report


def frame_values(result):
    lines = result.splitlines()
    require(lines and lines[0] == "version 3055000 threadsafe 1 keywords 147", "unexpected SQLite build")
    frames = []
    for line in lines[1:]:
        match = re.fullmatch(r"frame ([0-9a-f]{8})([0-9a-f]{8})", line)
        require(match is not None, f"bad frame output {line!r}")
        frames.append([int(part, 16) for part in match.groups()])
    require(frames == [[1, 0], [2, 2], [2, 2]], f"unexpected WAL output {frames!r}")
    return frames


class Build:
    def __init__(self, opt, mode, compiler):
        self.source = opt.sqlite.resolve()
        self.win = opt.windows
        self.target = "mingw" if self.win else "linux"
        self.mode = mode
        self.compiler = compiler
        self.gcc = compiler == "gcc"
        self.folder = opt.out.resolve() / mode / compiler
        self.folder.mkdir(parents=True)
        self.obj = self.folder / ("sqlite3.obj" if self.win else "sqlite3.o")
        self.exe = self.folder / ("client.exe" if self.win else "client")
        gcc = program("MINGW_CC", "x86_64-w64-mingw32-gcc") if self.win else program("GCC", "gcc")
        self.driver = [gcc if self.gcc else program("CLANG", "clang")]
        self.runner = [program("WINE", "wine")] if self.win else []
        self.link = [] if self.win else ["-ldl", "-lpthread", "-lm"]
        self.flags = ["-O2"] if self.win else ["-O2", "-fPIC"]
        if self.win and not self.gcc:
            self.driver += ["--target=x86_64-w64-windows-gnu", "--sysroot=" + str(opt.sysroot.resolve())]
            lib = subprocess.check_output([gcc, "-print-libgcc-file-name"], text=True).strip()
            self.link += ["-L" + str(Path(lib).resolve().parent)]
        if mode == "bundle":
            self.flags += ["-D" + s for s in BUNDLE]
            if not self.win:
                self.flags += ["-DHAVE_LOCALTIME_R"]

    def build(self):
        verify_source(self.source)
        args = [*self.driver, *self.flags, "-c", "sqlite3.c", "-o", str(self.obj)]
        database = self.folder / "compile_commands.json"
        save(database, [{"directory": str(self.source), "file": "sqlite3.c",
                         "arguments": args, "output": str(self.obj)}])
        print(self.target, self.mode, self.compiler, "compiling sqlite3.c", flush=True)
        subprocess.run(args, check=True, cwd=self.source)
        client = HERE / "sqlite_client.c"
        cmd = [*self.driver, "-O2", "-I" + str(self.source), "-Wall", "-Werror", str(client),
               str(self.obj), *self.link, "-o", str(self.exe)]
        subprocess.run(cmd, check=True)
        runner = [*self.runner, str(self.exe)]
        with tempfile.TemporaryDirectory(dir=self.folder) as temp:
            result = subprocess.check_output(runner, text=True, cwd=temp, timeout=180)
        (self.folder / "result.txt").write_text(result)
        frames = frame_values(result)
        print("  WAL", frames, flush=True)
        unit, expanded, report = inspect(self.folder, database, self.gcc, self.driver)
        require(unit["profile"] == self.target, "wrong compilation target")
        verify_source(self.source)
        report.update({"source": PIN, "client": sha256(client.read_bytes()), "link": cmd, "run": runner,
                       "frames": frames, "compiler": unit["build"]["version"],
                       "definitions": len(unit["definitions"]),
                       "same_name": sum(bool(d["symbol"]) for d in unit["definitions"]),
                       "candidates": [d["function"] for d in unit["definitions"] if "mode" in d]})
        return unit, expanded, report
