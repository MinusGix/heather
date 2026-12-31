"""Use the same preprocessed C for compilation and the allocator reader."""

import re
from pathlib import Path

from k1 import HERE, require
from linked_image import Image
from read import invoke, sha256
from resize_build import load, symbols

FILES = HERE / "pool"


def prepare(b, out, name, option):
    src = FILES / (name + ".c")
    pre, obj = out / (name + ".i"), out / (name + b.object)
    base = [b.cc, *b.flags, option, "-std=gnu11", "-Wall", "-Wextra", "-Werror"]
    headers = ["-I", b.source / "include", "-I", b.source / "src"] if name == "client" else []
    expand = list(map(str, [*base, *headers, "-E", src]))
    data = invoke(expand)
    pre.write_bytes(data)
    compile_args = [arg for arg in base if not arg.startswith("-D")]
    command = list(map(str, [*compile_args, "-c", pre, "-o", obj]))
    invoke(command)
    require(pre.read_bytes() == data, "changed compiler input")
    row = {"driver": b.name, "source": str(src), "source_sha256": sha256(src.read_bytes()),
           "preprocess": expand, "expanded": str(pre), "input_sha256": sha256(data), "compile": command,
           "object": str(obj), "object_sha256": sha256(obj.read_bytes())}
    if name == "banks":
        # The earlier extern declaration is followed by prototypes. Start
        # at the unique global definition. Consume the entire interval.
        start, = re.finditer(rb"^struct banks storage;$", data, re.M)
        end, = re.finditer(rb"^void \*bank_calloc\([^;{}]*\) \{", data, re.M)
        part = data[start.start():end.start()].rstrip()
        require(len(part) > 0 and part.endswith(b"}"), "missing allocator bodies")
        row.update(span=[start.start(), start.start() + len(part)], definitions_sha256=sha256(part))
    return row


def build(b, out, profile):
    dest = out / b.name
    dest.mkdir()
    return {"library": {**load(b, dest, profile), "archive": str(b.library)},
            "allocator": prepare(b, dest, "banks", "-Os"),
            "caller": prepare(b, dest, "client", "-O2")}


def storage(image):
    names = invoke(["nm", "--defined-only", "-P", image.path]).splitlines()
    item, = (line.split() for line in names if line.startswith(b"storage "))
    require(item[1] == b"B" and (len(item) == 3 or int(item[3], 16) == 24), "unexpected storage symbol")
    start = int(item[2], 16)
    section, = (flags for lo, hi, _, flags in image.sections if lo <= start and start + 24 <= hi)
    require(start % 8 == 0 and b"ALLOC" in section and not {b"CODE", b"READONLY", b"CONTENTS"} & section,
            "expected aligned writable .bss storage")
    return start


def relative(entry, data, at, length, target):
    value = int.from_bytes(data[at:at + 4], "little", signed=True)
    require(value >= 0 and entry + length + value == target, f"wrong relative address for {target:#x}")
    return value


def measure(image, library, allocator):
    windows = library["profile"] == "mingw"
    clang = allocator["driver"] == "clang"
    address, names = symbols(image)
    entry = image.address("uv__malloc")
    length = (15 if windows else 14) if library["driver"] == "clang" else 19
    offset, code = image.block(entry, length, b"CODE")
    i = 8 if windows else 7
    slot = relative(entry, code, i, i + 4, address)
    handler = image.address("bank_malloc")
    body_at, body = image.block(handler, 43 if clang else 40, b"CODE")
    table = storage(image)
    i = len(body) - 25
    disps = [relative(handler, body, i + a, i + end, table + delta)
             for a, end, delta in ((3, 8, 0), (13, 17, 0), (20, 24, 8))]
    release = image.address("bank_free")
    free_at, free = image.block(release, 17 if clang else 15, b"CODE")
    free_disp = relative(release, free, 8 if clang else 10, len(free) - 1, table)
    return {"entry": entry, "offset": offset, "bytes": code.hex(), "relative": slot, "address": address,
            "symbols": names, "handler": handler, "storage": table,
            "malloc": {"offset": body_at, "bytes": body.hex(), "relative": disps},
            "free": {"offset": free_at, "entry": release, "bytes": free.hex(), "relative": free_disp}}


def trials(data):
    # Two policies. All old lengths from null through 256. Requests
    # 0..257 and two extreme sizes. Compute byte counts independently.
    successes = 2 * 257 * 256
    saved = sum(2 * min(i, n) for i in range(257) for n in range(1, 257))
    empty = 2 * (257 + 3)
    zeros = sum(256 // n for n in range(1, 257))
    expected = (f"{2 * 257 * 260} cases, {successes} succeeded, {saved} bytes, "
                f"{256 * 3} kept, {256 * 3} released, {empty} empty, {zeros} zeroed")
    require(data.decode("ascii").splitlines() == [expected], "unexpected allocator results")
    return expected


def link(caller, allocator, builds, out):
    lib = builds[caller.name]["library"]
    client = builds[caller.name]["caller"]
    hooks = builds[allocator.name]["allocator"]
    name = caller.name + "_" + allocator.name
    path = out / (name + caller.suffix)
    command = list(map(str, [caller.cc, *caller.flags, client["object"], hooks["object"],
                             caller.library, *caller.link, *caller.libraries, "-o", path]))
    invoke(command)
    require(sha256(caller.library.read_bytes()) == lib["archive_sha256"], "changed archive")
    for row in (hooks, client):
        require(sha256(Path(row["object"]).read_bytes()) == row["object_sha256"], "changed input object")
    image = Image(path, lib["profile"])
    site = measure(image, lib, hooks)
    run = [*caller.runner, str(path)]
    result = invoke(run)
    observed = trials(result)
    (out / (name + ".txt")).write_bytes(result)
    print(name, observed, flush=True)
    return {"library": caller.name, "allocator": allocator.name, "link": command, "exe": image.identity(),
            "site": site, "command": run, "trials": observed, "trials_sha256": sha256(result)}
