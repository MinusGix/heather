"""Recover typed integer expressions from an existing build, audit or fresh compilation."""

import json
from pathlib import Path

from audit import output_file, symbols
from compile_commands import Compilation, arguments, profile
from frame import proposals
from k1 import require
from leaves import definition, offsets
from matrix import indexed
from read import Unsupported, invoke, preprocess, sha256
from scalar_ast import FUNCTION, select


def overflow(args):
    if any(a in ("-ftrapv", "-fno-wrapv", "-fstrict-overflow") for a in args):
        raise Unsupported("use one overflow policy per compilation")
    return "wrap" if any(a in ("-fwrapv", "-fno-strict-overflow") for a in args) else "strict"


def find(unit, label, out, skipped, selected=None, *, expanded=None):
    obj = Path(unit["object"])
    info, jobs = proposals(obj, label, selected)
    require(info["sha256"] == unit["object_sha256"] and "unavailable" not in info, f"unavailable {obj}")
    if "abi" in info:
        require(info["abi"] == ("sysv" if unit["profile"] == "linux" else "windows"), f"wrong ABI for {obj}")
    names = {f["function"]: f for f in unit["definitions"]}
    candidates = [(name, pc, plan) for name, pc, plan in jobs
                  if not plan.size and name in names and not names[name].get("certificate")]
    offered = {name for name, _, _ in candidates}
    for row in info["symbols"]:
        name = row["name"]
        if name not in offered:
            reason = ("no matching definition in this fragment" if name not in names else
                      "already checked" if names[name].get("certificate") else
                      row.get("reason", "accesses data memory"))
            skipped.append(dict(id=name, reason=reason, object=str(obj)))
    if not candidates:
        return None
    if expanded is None:
        expanded = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(expanded) == unit["input_sha256"], f"changed C input for {obj}")
    spans = offsets(unit, expanded, (FUNCTION,)) if "gcc_info" in unit else {}
    found = []
    for name, pc, plan in candidates:
        fn = names[name]
        require(fn["symbol"]["offset"] == pc, f"different symbol location for {name}")
        try:
            match = select(expanded, definition(fn, spans), name, unit["profile"], unit["std"])
        except Unsupported as exc:
            skipped.append(dict(id=name, reason=str(exc), object=str(obj)))
            continue
        match["machine"] = dict(start=pc, lines=[b.hex() for b in plan.lines], cmov=plan.cmov)
        found.append(match)
    if not found:
        return None
    entry = label + str(unit["entry"])
    path = out / f"unit{entry}.i"
    path.write_bytes(expanded)
    kept = {key: unit[key] for key in ("object", "object_sha256", "source", "source_sha256", "input_sha256",
                                       "profile", "preprocess", "std", "build")}
    mode = overflow(unit["build"]["arguments"])
    return dict(**kept, entry=entry, expansion=str(path), mode=mode, abi=info["abi"], functions=found)


def collect(paths, out, selected=None):
    units, builds, skipped = [], [], []
    for index, path in enumerate(paths):
        data = path.read_bytes()
        label = f"Build{index}_"
        builds.append(dict(path=str(path.resolve()), sha256=sha256(data), label=label))
        for unit, names in indexed(json.loads(data)).values():
            if not selected or selected in names:
                found = find(unit, label, out, skipped, selected)
                if found:
                    units.append(found)
    return dict(units=units, builds=builds, skipped=skipped)


def integer_profile(macros):
    sizes = (line.split() for line in macros.splitlines()
             if line.startswith((b"#define __INT_MAX__ ", b"#define __SIZEOF_INT__ ")))
    values = {key: int(n, 0) for _, key, n in sizes}
    require(values == {b"__INT_MAX__": 2 ** 31 - 1, b"__SIZEOF_INT__": 4},
            "expected 32-bit int")
    return profile(macros)


def locate(unit, data, obj, index, out, selected, skipped):
    """Identify main-file definitions without having to reparse the project's headers."""
    table = symbols(obj)
    spans = offsets(unit, data, (FUNCTION,))
    by_name = {}
    for (name, _), locs in spans.items():
        by_name.setdefault(name, []).extend(locs)
    unit["definitions"] = [dict(function=k, definition=locs[0], symbol=table[k])
                           for k, locs in by_name.items() if len(locs) == 1 and k in table]
    if selected and (selected not in table or table[selected]["binding"] != "T"):
        skipped.append(dict(id=selected, reason="no global text symbol", object=str(obj)))
    return find(unit, f"Build{index}_", out, skipped, selected, expanded=data)


def existing(path, database, entry, index, out, selected, skipped):
    """Use exactly one configured preprocessing command and its existing output object."""
    database = database.resolve()
    original = database.read_bytes()
    job = Compilation.select(database, path, entry)
    row = json.loads(original)[job.entry]
    obj = output_file(row, job).resolve()
    require(obj.is_file(), f"missing object {obj}, build the project first")
    macros = invoke(job.probe, b"", job.directory)
    target, std = integer_profile(macros)
    unit = dict(entry=job.entry, profile=target, object=str(obj), object_sha256=sha256(obj.read_bytes()))
    _, data = preprocess(path, target, std, (), unit, job)
    found = locate(unit, data, obj, index, out, selected, skipped)
    require(database.read_bytes() == original and sha256(obj.read_bytes()) == unit["object_sha256"]
            and sha256(path.read_bytes()) == unit["source_sha256"], "build changed while reading it")
    provenance = dict(path=str(database), sha256=sha256(original), source=unit["source"], command_index=job.entry,
                      profile=target, std=std, object=str(obj), object_sha256=unit["object_sha256"],
                      entry=found["entry"] if found else None)
    return found, provenance


def direct(path, out, index, driver, flags, selected, skipped):
    """Check the build's x64 profile, then compile the exact saved expansion."""
    args = [driver, *flags]
    target, std = integer_profile(invoke([*args, "-x", "c", "-E", "-dM", "-"], b""))
    cpp = [*args, "-E", str(path)]
    source = path.read_bytes()
    data = invoke(cpp)
    stem = out / f"unitBuild{index}_0"
    expanded = stem.with_suffix(".i")
    expanded.write_bytes(data)
    obj = stem.with_suffix(".o")
    command = [*args, "-c", str(expanded), "-o", str(obj)]
    invoke(command)
    require(path.read_bytes() == source and expanded.read_bytes() == data, "source changed during compilation")
    build = dict(directory=str(Path.cwd()), arguments=command, version=invoke([driver, "--version"]).decode().splitlines()[0])
    unit = dict(entry=0, source=str(path), source_sha256=sha256(source), build=build, profile=target, std=std,
                preprocess=cpp, input_sha256=sha256(data), object=str(obj), object_sha256=sha256(obj.read_bytes()))
    return locate(unit, data, obj, index, out, selected, skipped)


def check_builds(record):
    units = record["units"]
    sources = record.get("builds", ())
    for i, b in enumerate(sources):
        raw = Path(b["path"]).read_bytes()
        require(sha256(raw) == b["sha256"], "changed inventory or compilation database")
        if "command_index" not in b:
            continue  # An inventory can select many source files.
        j = b["command_index"]
        rows = json.loads(raw)
        require(len(units) == len(sources) and 0 <= j < len(rows), "changed compilation selection")
        u, row = units[i], rows[j]
        require(u["entry"] == b["entry"] == f"Build{i}_{j}" and j == u["build"]["entry"]
                and Compilation.source(j, row) == Path(u["source"])
                and Path(row["directory"]) == Path(u["build"]["directory"])
                and arguments(row) == u["build"]["arguments"]
                and all(b[key] == u[key] for key in ("group", "source", "object", "object_sha256", "profile", "std")),
                "different build command or scalar object")


def checked(out, record):
    """Validate the receipt against the original local files before consuming it."""
    from k1 import verify_replay
    from object_tables import coff, elf

    entries = verify_replay(out, "proof", record["proof"])
    check_builds(record)
    for u in record["units"]:
        source = Path(u["source"]).read_bytes()
        data = Path(u["expansion"]).read_bytes()
        obj = Path(u["object"]).read_bytes()
        require(sha256(source) == u["source_sha256"] and sha256(data) == u["input_sha256"]
                and sha256(obj) == u["object_sha256"], "changed scalar source, expansion or object")
        abi = "sysv" if u["profile"] == "linux" else "windows"
        require(abi == u["abi"] and overflow(u["build"]["arguments"]) == u["mode"],
                "changed scalar ABI or overflow policy")
        start = (elf if abi == "sysv" else coff)(obj)[2]
        for i, f in enumerate(u["functions"]):
            require(f["theorem"] == f"Unit{u['entry']}::Entry{i}::accepted", "different scalar theorem")
            for key, (a, b) in f["spans"].items():
                require(0 <= a < b <= len(data) and sha256(data[a:b]) == f["sha256"][key],
                        "different scalar source interval")
            at = start + f["machine"]["start"]
            code = bytes.fromhex("".join(f["machine"]["lines"]))
            require(at >= start and code and obj[at:at + len(code)] == code, "different scalar instructions")
    return entries
