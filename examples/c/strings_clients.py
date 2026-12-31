"""Cross-link libuv callers with the original member or an edited expansion."""

import json
from pathlib import Path
import re

from due_select import compile_expanded
from flag_clients import digest
from k1 import HERE, require
from libuv import Build
import lift_input
from linked_image import Image
from move_clients import text
from read import invoke, sha256
from strings_cases import vectors
from strings_input import NAME, ranges, revise


def collect(cfg, cc):
    path = cfg.build / cc.name / "extended/inventory.json"
    record = path.read_bytes()
    unit, = [u for u in json.loads(record) if Path(u["source"]).name == "strscpy.c"]
    directory = Path(unit["build"]["directory"])
    source, obj = Path(unit["source"]), Path(unit["object"])
    require(source == cc.source / "src/strscpy.c" and Path(unit["preprocess"][0]).resolve() == Path(cc.cc).resolve()
            and unit["profile"] == ("mingw" if cfg.windows else "linux"), "unexpected source or compiler")
    require(("clang_version" if cc.clang else "gcc_info") in unit, "compiler differs from selected driver")
    require(digest(source) == unit["source_sha256"] and digest(obj) == unit["object_sha256"], "changed C or object")
    archive = directory / "libuv.a"
    require(invoke(["ar", "t", archive]).splitlines().count(obj.name.encode()) == 1
            and invoke(["ar", "p", archive, obj.name]) == obj.read_bytes(), "different archive member")
    folder = cfg.out / cc.name
    folder.mkdir()
    data = invoke(unit["preprocess"], cwd=directory)
    require(sha256(data) == unit["input_sha256"], "changed preprocessing output")
    probe = folder / "types.i"
    probe.write_bytes(data + b"""
_Static_assert((unsigned char)-1 == 255 && (char)-1 == -1, "signed 8-bit char");
_Static_assert(sizeof(int) == 4 && sizeof(ssize_t) == 8 && (ssize_t)-1 < 0, "signed result");
_Static_assert(sizeof(size_t) == 8 && (size_t)-1 > 0, "unsigned capacity");
_Static_assert(UV_E2BIG == """ + (b"-4093" if cfg.windows else b"-7") + b""", "error value");
""")
    _, probe_command = compile_expanded(unit, probe)
    row = {k: unit[k] for k in ("source", "source_sha256", "entry", "profile", "std", "preprocess")}
    row.update(driver=cc.name, compiler=invoke([cc.cc, "--version"]).decode().splitlines()[0],
               inventory=str(path), inventory_sha256=sha256(record), directory=str(directory),
               check_types=probe_command, probe_sha256=digest(probe), archive=str(archive), archive_sha256=digest(archive))
    versions = {}
    for version, content in [("forward", data), ("scan", revise(data, ranges(data)))]:
        inp = folder / (version + ".i")
        inp.write_bytes(content)
        rebuilt, compiler = compile_expanded(unit, inp)
        code = text(rebuilt, folder)
        original = version == "forward"
        if original:
            require(text(obj, folder) == code, "recompiling the original expansion changed .text")
        member = obj if original else rebuilt
        versions[version] = dict(expansion=str(inp), input_sha256=digest(inp), ranges=ranges(content),
                                 object=str(member), object_sha256=digest(member), command=compiler,
                                 rebuilt_sha256=digest(rebuilt), text_sha256=code)
    row["versions"] = versions
    row["function"], _ = lift_input.read(obj, NAME)
    require(row["function"]["target"] == ("windows" if cfg.windows else "linux") and row["function"]["internal"]
            and row["function"]["object_sha256"] == unit["object_sha256"], "unexpected function")
    return row


def sites(exe, windows):
    """Keep the observed entry and all immediate near calls to it in main."""
    target = "windows" if windows else "linux"
    image = Image(exe, target)
    address = image.address(NAME)
    listing = invoke(["objdump", "-dw", "--disassemble=main", exe])
    calls = []
    for m in re.finditer(rb"^\s*([0-9a-f]+):\s+e8(?:\s+[0-9a-f]{2}){4}\s+callq?\s", listing, re.M):
        pc = int(m[1], 16)
        offset, raw = image.block(pc, 5, b"CODE")
        if raw[0] == 0xe8 and pc + 5 + int.from_bytes(raw[1:], "little", signed=True) == address:
            calls.append(dict(pc=pc, offset=offset, bytes=raw.hex()))
    require(calls, f"missing direct call in {exe}")
    return dict(**image.identity(), address=address, calls=calls)


def run_builds(cfg, report):
    inputs, expected, counts = vectors(cfg.windows)
    report.update(summary=counts, inputs_sha256=sha256(inputs), expected={k: sha256(v) for k, v in expected.items()},
                  clients=[])
    compilers = [Build(cfg, clang) for clang in (False, True)]
    rows = [collect(cfg, cc) for cc in compilers]
    report["providers"] = rows
    src = HERE / "strings/client.c"
    for caller in compilers:
        obj = cfg.out / ("call_" + caller.name + caller.object)
        command = [caller.cc, *caller.flags, "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2",
                   "-I" + str(caller.source / "include"), "-I" + str(caller.source / "src"),
                   "-c", str(src), "-o", str(obj)]
        invoke(command)
        client = digest(obj)
        for row in rows:
            for label, item in row["versions"].items():
                exe = cfg.out / ("_".join((caller.name, row["driver"], label)) + caller.suffix)
                replacement = [] if label == "forward" else [item["object"]]
                link = [caller.cc, *caller.flags, str(obj), *replacement, row["archive"], *caller.link,
                        *caller.libraries, "-o", str(exe)]
                invoke(link)
                require(digest(obj) == client and digest(Path(row["archive"])) == row["archive_sha256"]
                        and digest(Path(item["object"])) == item["object_sha256"], "changed link inputs")
                evidence = sites(exe, cfg.windows)
                if label == "forward":
                    info, _ = lift_input.read(Path(item["object"]), NAME, image=exe)
                    evidence["loaded"] = info.pop("linked")
                    require(info == row["function"] and evidence["loaded"]["sha256"] == evidence["sha256"],
                            "different code in the linked function")
                actual = invoke([*caller.runner, exe], bytes(inputs))
                require(actual == expected[label] and digest(exe) == evidence["sha256"],
                        f"unexpected response or changed executable at {exe}")
                report["clients"].append(dict(caller=caller.name, provider=row["driver"], version=label,
                                              source_sha256=digest(src), compile=command, client_sha256=client,
                                              link=link, observed=evidence, result_sha256=sha256(actual),
                                              calls=counts["calls"]))
                print(caller.name, row["driver"], label, counts["calls"], "calls,", len(evidence["calls"]), "sites",
                      flush=True)
