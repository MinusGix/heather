"""Recover typed integer expressions from trusted audit results or one fresh compilation."""

import json
from pathlib import Path

from frame import proposals
from k1 import require
from leaves import definition, offsets
from matrix import indexed
from read import Unsupported, invoke, sha256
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


def direct(path, out, index, driver, flags, selected, skipped):
    """Check the build's x64 profile, then compile the exact saved expansion."""
    from audit import symbols
    from compile_commands import profile

    args = [driver, *flags]
    macros = invoke([*args, "-x", "c", "-E", "-dM", "-"], b"")
    target, std = profile(macros)
    sizes = (line.split() for line in macros.splitlines()
             if line.startswith((b"#define __INT_MAX__ ", b"#define __SIZEOF_INT__ ")))
    values = {key: int(n, 0) for _, key, n in sizes}
    require(values == {b"__INT_MAX__": 2 ** 31 - 1, b"__SIZEOF_INT__": 4},
            "expected 32-bit int")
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
    table = symbols(obj)
    spans = offsets(unit, data, (FUNCTION,))
    by_name = {}
    for (name, _), locs in spans.items():
        by_name.setdefault(name, []).extend(locs)
    unit["definitions"] = [dict(function=k, definition=locs[0], symbol=table[k])
                           for k, locs in by_name.items() if len(locs) == 1 and k in table]
    if selected and selected not in table:
        skipped.append(dict(id=selected, reason="no text symbol", object=str(obj)))
    return find(unit, f"Build{index}_", out, skipped, selected, expanded=data)
