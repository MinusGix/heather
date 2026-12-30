"""Build the same pair of searches and two address comparisons with clang-cl and LLD.

The input is a compilation database with argument arrays on a POSIX host.
The Windows SDK and runtime are not needed to compile the DLLs.
"""

import shutil

from audit import output_file
from check import HERE, source
from compile_commands import Compilation, Unsupported, profile, program
from edits import write
from k1 import require
import read
from read import invoke, sha256

FILES = HERE / "identity"
SEARCHES = ("find_byte", "find_in_lanes")
EXPORTS = (*SEARCHES, "direct", "separate")
MODES = ("icf", "noicf", "safeicf")


def database(out):
    cc = program("CLANG_CL", "clang-cl")
    for name in ("call.c", "equal.c", "check.h"):
        shutil.copyfile(FILES / name, out / name)
    unit = out / "pair.c"
    unit.write_bytes(source("find_in_lanes").read_bytes() + (HERE / "early.c").read_bytes())
    rows = []
    flags = [cc, "/nologo", "/std:c17", "/O2", "/Brepro", "/clang:-ffreestanding"]
    for tag in ("pair", "call", "equal"):
        src = tag + ".c"
        args = [*flags, "/TC", "/c", src, "/Fo" + tag + ".obj"]
        rows.append(dict(directory=str(out), file=src, arguments=args))
    path = out / "compile_commands.json"
    write(path, rows)
    return path, rows


def witnesses(out, tree, data, receipt):
    for name in SEARCHES:
        graph, info = read.load(tree, "windows", name, data, "function", "find_byte")
        folder = out / name
        read.save_checked(folder, graph, data, {**receipt, **info})


def options(folder):
    """Test that both passes use the recorded driver and only the first sees the macros."""
    from audit import inventory

    folder.mkdir()
    (folder / "local headers").mkdir()
    (folder / "local headers" / "pick.h").write_text("#define RETURNED (A + B)\n")
    src = folder / "selected file.c"
    src.write_text('#include "pick.h"\n'
                   '#if !defined(_M_X64) || !defined(_MSC_VER) || __STDC_VERSION__ != 201112L\n'
                   '#error wrong profile\n#endif\n'
                   'unsigned selected(void) { return RETURNED; }\n')
    cc = program("CLANG_CL", "clang-cl")
    args = [cc, "/nologo", "/TC", "/std:c11", "/clang:-ffreestanding", "/I", "local headers",
            "/DA=1", "/UA", "/DA=3", "/D", "B=5", "/Gy-", "/c", src.name, "/Fochosen.obj"]
    row = {"directory": str(folder), "file": src.name, "arguments": args}
    path = folder / "compile_commands.json"
    write(path, [row])
    invoke(args, cwd=folder)
    for build in (False, True):
        unit, = inventory(path, "cl", build_warnings=build)
        require("unparsed" not in unit and "unavailable" not in unit, unit)
        require(unit["profile"] == "windows" and unit["std"] == "c11", unit)
        require(unit["parse_directory"] == str(folder), unit["parse_directory"])
        require(unit["definitions"][0].get("symbol", {}).get("binding") == "T", unit)
        require(unit["parse"][0] == cc and "/DA=3" not in unit["parse"] and "/DA=3" in unit["preprocess"],
                unit["parse"])
    expanded = invoke(Compilation.select(path, src).cpp, cwd=folder)
    require(b"return (3 + 5);" in expanded, expanded[-160:])
    bad = [{**row, "arguments": [*args, x]}
           for x in ["/TP", "/Zp1", "/Foother.obj", "/clang:-fshort-enums", "@flags.rsp", src.name]]
    bad.append({"directory": str(folder), "file": src.name, "command": " ".join(args)})
    bad.append({**row, "arguments": [*args[:-1], "/Fo", "chosen.obj"]})
    for item in bad:
        try:
            Compilation.from_row(0, item)
        except Unsupported:
            continue
        raise RuntimeError(f"unexpected clang-cl selection {item}")
    print("Loaded the C11 command twice and refused eight incompatible or ambiguous commands.", flush=True)


def declarations(tree, expanded, tag):
    """Keep the expanded declaration ranges for the comparison TUs, including their shared typedef."""
    names = {"Search", *SEARCHES, "equal", "direct", "separate"}
    rows = []
    for item in tree["inner"]:
        if item.get("name") not in names:
            continue
        start, end = read.span(item)
        is_body = any(k.get("kind") == "CompoundStmt" for k in item.get("inner", []))
        if not is_body:
            require(expanded[end:end + 1] == b";", "expected a declaration ending in a semicolon")
            end += 1
        txt = expanded[start:end]
        rows.append(dict(name=item["name"], definition=is_body, span=[start, end],
                         text=txt.decode("ascii"), sha256=sha256(txt)))
    expected = ["direct", "separate"] if tag == "call" else ["equal"]
    require([x["name"] for x in rows if x["definition"]] == expected, rows)
    require([x["name"] for x in rows if not x["definition"]] == ["Search", *SEARCHES, "equal"], rows)
    return rows


def compile_units(out):
    path, rows = database(out)
    records = {}
    for row in rows:
        src = out / row["file"]
        tag = src.stem
        job = Compilation.select(path, src)
        target, std = profile(invoke(job.probe, b"", out))
        require((target, std) == ("windows", "c17") and job.cl, job)
        rec = {}
        unit = src.with_suffix(".i")
        tree, expanded = read.translation_unit(src, target, std, receipt=rec, save_input=unit, build=job)
        # The driver infers cpp-output from .i. Forcing /TC here would preprocess twice.
        original = output_file(row, job)
        saved = out / (tag + "-expanded.obj")
        args = [job.cpp[0], *job.cl.flags, "/c", unit.name, "/Fo" + saved.name]
        invoke(job.argv, cwd=out)
        invoke(args, cwd=out)
        obj = original.read_bytes()
        require(obj == saved.read_bytes(), f"{tag}: builds of .c and .i differ")
        rec.update(compile_expanded=args, object=original.name, object_sha256=sha256(obj),
                   expanded_object_sha256=sha256(saved.read_bytes()))
        if tag == "pair":
            witnesses(out, tree, expanded, rec)
        else:
            rec["declarations"] = declarations(tree, expanded, tag)
        records[tag] = rec
        print(original.name, len(obj), "bytes. C and preprocessed builds are identical.", flush=True)
    # The line markers for different file names can have different lengths.
    headers = [[d["text"] for d in records[tag]["declarations"][:4]] for tag in ("call", "equal")]
    require(headers[0] == headers[1], "different declarations in call.c and equal.c")
    return records


def link(out, units):
    lld = program("LLD_LINK", "lld-link")
    report = {"version": invoke([lld, "--version"]).decode().strip(), "images": {}}
    flags = ["/dll", "/nologo", "/noentry", "/nodefaultlib", "/machine:x64", "/opt:ref", "/timestamp:0"]
    objects = [info["object"] for info in units.values()]
    for mode in MODES:
        folder = out / mode
        folder.mkdir()
        dll = folder / "search.dll"
        argv = [lld, *flags, "/opt:" + mode, *("/export:" + n for n in EXPORTS),
                "/out:" + str(dll.relative_to(out)), *objects]
        invoke(argv, cwd=out)
        report["images"][mode] = {"command": argv, "sha256": sha256(dll.read_bytes())}
    images = report["images"]
    require(images["icf"]["sha256"] != images["noicf"]["sha256"] == images["safeicf"]["sha256"],
            "expected two different DLLs and agreement between SAFEICF and NOICF")
    return report


def run(out, report):
    cc = program("MINGW_CC", "x86_64-w64-mingw32-gcc")
    wine = program("WINE", "wine")
    cc_args = [cc, "-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", str(FILES / "ask.c"), "-o", "ask.exe"]
    invoke(cc_args, cwd=out)
    report["client"] = {"compile": cc_args, "source_sha256": sha256((FILES / "ask.c").read_bytes()),
                        "image_sha256": sha256((out / "ask.exe").read_bytes()), "wine": wine}
    for mode, info in report["images"].items():
        dll = out / mode / "search.dll"
        require(sha256(dll.read_bytes()) == info["sha256"], "changed DLL")
        args = [wine, "ask.exe", mode + "\\search.dll"]
        values = list(map(int, invoke(args, cwd=out).split()))
        a, b, x, y, equal, direct, separate, calls = values
        require((a == b) == (equal == 1) and equal == separate == int(mode == "icf")
                and direct == 0 and calls == 186368, (mode, values))
        info.update(run=args, offsets=dict(zip(EXPORTS, [a, b, x, y])), equal=equal,
                    direct=direct, separate=separate, calls=calls)
        print(mode, f"{a:#x} {b:#x}", "addresses", equal, "direct", direct,
              "separate", separate, "search calls", calls, flush=True)
