"""Measure the actual allocator wrappers, their calling context and the installed slot."""

import json
from pathlib import Path
import re

from accessors import observations
from errno_proof import measure
from k1 import HERE, require
from leaves import definition, offsets
from linked_image import Image
from read import invoke, sha256

SOURCE = "77a095249d0ff54053f435a7cc28daade68f8e67ad6f7ac95105901edce7fdf8"
WRAPPERS = ("uv__malloc", "uv__free", "uv__realloc", "uv__reallocf")
INSTALL = "uv_replace_allocator"
ZEROED = re.compile(rb"^static void \*zeroed\([^;{}]*\)\s*\{.*?^\}", re.M | re.S)
# Only locate candidates in GCC's expansion. Confirm the source filename
# and declaration line against -aux-info, then use the reader in Heather.
BODY = re.compile(rb"(?:void\*?|int) (?P<name>uv__(?:malloc|free|reallocf?)|uv_replace_allocator)"
                  rb"\([^;{}]*\)\s*\{.*?\n\}", re.S)
FILES = HERE / "resize"


def common_unit(b, dest, profile):
    """Recover the exact uv-common.c expansion and its recorded archive member."""
    inventory = b.report / "inventory.json"
    source = b.source / "src/uv-common.c"
    units = json.loads(inventory.read_bytes())
    unit, = [u for u in units if Path(u["source"]) == source]
    require(unit["source_sha256"] == sha256(source.read_bytes()) == SOURCE, "expected libuv 1.52.1 uv-common.c")
    require(unit["profile"] == profile and unit["std"] == "gnu11", "wrong target profile or dialect")
    require(Path(unit["preprocess"][0]).resolve() == Path(b.cc).resolve(), "expected the build's driver")
    obj = Path(unit["object"])
    member = obj.name
    require(invoke(["ar", "t", b.library]).splitlines().count(member.encode()) == 1, "ambiguous archive member")
    require(sha256(invoke(["ar", "p", b.library, member])) == unit["object_sha256"] == sha256(obj.read_bytes()),
            "the library does not contain the recorded object")
    expanded = invoke(unit["preprocess"], cwd=unit["build"]["directory"])
    require(sha256(expanded) == unit["input_sha256"], "changed expansion")
    (dest / "unit.i").write_bytes(expanded)
    return unit, expanded


def load(b, dest, profile):
    inventory = b.report / "inventory.json"
    unit, expanded = common_unit(b, dest, profile)
    source, obj = Path(unit["source"]), Path(unit["object"])
    index = {} if b.clang else offsets(unit, expanded, (BODY,))
    parts = {}
    for name in (*WRAPPERS, INSTALL):
        fn, = [d for d in unit["definitions"] if d["function"] == name]
        span = definition(fn, index)
        require(span, f"no unambiguous definition of {name}")
        data = expanded[slice(*span)]
        parts[name] = {"range": span, "sha256": sha256(data)}
        (dest / (name + ".i")).write_bytes(data)
    getter = "_errno" if profile == "mingw" else "__errno_location"
    probe = (FILES / "probe.inc").read_bytes().replace(b"HEATHER_ERRNO", getter.encode())
    measured = observations(dest, unit, expanded, probe, 7)
    invalid = -4071 if profile == "mingw" else -22
    require(measured["values"] == [32, 8, 0, 8, 16, 24, invalid % 2**32], "unexpected slots or UV_EINVAL")
    obj_probe = dest / "measured.o"
    raw = dest / "null.bin"
    invoke(["objcopy", "--only-section=.hnull", "-O", "binary", obj_probe, raw])
    nulls = raw.read_bytes()
    require(nulls == bytes(32), "expected four all-zero null function pointers")
    require(b"RELOCATION RECORDS" not in invoke(["objdump", "-r", "-j", ".hnull", obj_probe]),
            "unexpected relocation on a null pointer")
    measured["nulls"] = nulls.hex()
    return {"driver": b.name, "profile": profile, "inventory": str(inventory),
            "inventory_sha256": sha256(inventory.read_bytes()), "unit": str(source), "source_sha256": SOURCE,
            "build": unit["build"], "preprocess": unit["preprocess"], "expansion_sha256": sha256(expanded),
            "object": str(obj), "object_sha256": unit["object_sha256"], "archive_sha256": sha256(b.library.read_bytes()),
            "sources": parts, "getter": getter, "probe": measured}


def symbols(image):
    # The abstract slot has read/write rights. Check the file locates
    # it in ordinary writable data. Its value after installation comes
    # from the dynamic state, never from the initial bytes of the file.
    lines = invoke(["nm", "--defined-only", "-P", image.path]).decode().splitlines()
    entries = [row.split() for row in lines if row.startswith("uv__allocator")]
    require(all(row[1] == "d" for row in entries), "expected local data")
    names = [row[0] for row in entries]
    require(names in (["uv__allocator"], [f"uv__allocator.{i}" for i in range(4)]), "unexpected allocator layout")
    address = int(entries[0][2], 16)
    for i, row in enumerate(entries):
        require(int(row[2], 16) == address + 8 * i, "noncontiguous slots")
        if len(row) == 4:
            require(int(row[3], 16) == 32 // len(entries), "unexpected slot size")
    sections = [flags for start, end, _, flags in image.sections if start <= address and address + 32 <= end]
    require(len(sections) == 1 and {b"ALLOC", b"LOAD", b"DATA"} <= sections[0] and b"READONLY" not in sections[0],
            "expected one writable allocator table")
    return address, names


def binding(image, slot, windows):
    if windows:
        table = invoke(["nm", "--defined-only", "-P", image.path]).splitlines()
        hits = [int(c[2], 16) for line in table if (c := line.split())[:2] == [b"__imp_calloc", b"I"]]
    else:
        table = invoke(["objdump", "-R", image.path]).splitlines()
        hits = [int(c[0], 16) for line in table if len(c := line.split()) == 3
                and c[1] == b"R_X86_64_GLOB_DAT" and c[2].split(b"@")[0] == b"calloc"]
    require(hits == [slot], "expected the unique calloc import slot")
    sections = [flags for start, end, _, flags in image.sections if start <= slot and slot + 8 <= end]
    require(len(sections) == 1 and {b"ALLOC", b"LOAD", b"DATA"} <= sections[0], "unexpected import section")


def run(b, dest, profile):
    dest.mkdir()
    row = load(b, dest, profile)
    client = FILES / "client.c"
    path = dest / ("client" + b.suffix)
    inputs = list(map(str, [b.cc, *b.flags, "-O2", "-std=gnu11", "-Wall", "-Wextra", "-Werror"]))
    expand = inputs + ["-I", str(b.source / "include"), "-I", str(b.source / "src"), "-E", str(client)]
    expanded = invoke(expand)
    pre = dest / "client.i"
    pre.write_bytes(expanded)
    fn, = ZEROED.finditer(expanded)
    (dest / "zeroed.i").write_bytes(fn.group())
    # Feed the observed expansion itself to the compiler. Leave the
    # target flags in place and omit the preprocessor definitions.
    command = [x for x in inputs if not x.startswith("-D")]
    command += list(map(str, [pre, b.library, *b.link, *b.libraries, "-o", path]))
    invoke(command)
    require(sha256(b.library.read_bytes()) == row["archive_sha256"], "changed archive")
    execute = [*b.runner, str(path)]
    image = Image(path, profile)
    result = invoke(execute)
    rows = result.splitlines()
    require(len(rows) == 36, "unexpected trial count")
    expected = -4071 if profile == "mingw" else -22
    require(rows[:15] == [f"switch {mask} {expected} 8 M null".encode() for mask in range(1, 16)]
            and rows[-1] == b"switch 0 0 17 - zeroed", "unexpected registration results")
    (dest / "trials.txt").write_bytes(result)
    address, names = symbols(image)
    handler = image.address("allocate")
    replacement = image.address("zeroed")
    require(handler != replacement, "indistinguishable allocation entries")
    entry = image.address("uv__malloc")
    windows = profile == "mingw"
    length = (15 if windows else 14) if b.clang else 19
    offset, code = image.block(entry, length, b"CODE")
    i = 8 if windows else 7
    relative = int.from_bytes(code[i:i + 4], "little", signed=True)
    require(relative >= 0 and entry + i + 4 + relative == address, "unexpected malloc destination")
    setter = image.address(INSTALL)
    start, body = image.block(setter, 101 if b.clang else 62, b"CODE")
    entry_at, new = image.block(replacement, 13, b"CODE")
    landing = image.address("calloc" if windows else "calloc@plt")
    jump = int.from_bytes(new[-4:], "little", signed=True)
    require(replacement + len(new) + jump == landing, "expected a tail jump to calloc")
    stub_at, stub = image.block(landing, 6, b"CODE")
    cell = int.from_bytes(stub[-4:], "little", signed=True)
    slot = landing + len(stub) + cell
    binding(image, slot, windows)
    alternate = {"range": fn.span(), "sha256": sha256(fn.group()), "preprocess": expand,
                 "expansion_sha256": sha256(expanded), "offset": entry_at, "bytes": new.hex(),
                 "delta": jump, "landing": landing, "stub": stub.hex(), "stub_offset": stub_at,
                 "cell": cell, "slot": slot}
    row.update(client_sha256=sha256(client.read_bytes()), command=command, execute=execute,
               trials_sha256=sha256(result), binary=image.identity(), entry=entry, offset=offset,
               bytes=code.hex(), relative=relative, address=address, symbols=names, handler=handler,
               replacement=replacement, zeroed=alternate,
               setter={"entry": setter, "offset": start, "bytes": body.hex()})
    row["free"] = measure(dest, row, image)
    return row
