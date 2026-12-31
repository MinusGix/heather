"""Follow table cells to literals and calls in the linked error-name routine."""

from pathlib import Path

from errname_path import block, build as compiler, displacement, jump
from k1 import require
from linked_image import Image


# Byte offsets of the two table loads, default and direct arms in each
# observed layout. The proof must justify every branch, including holes.
LAYOUT = {
    "gcc": (0x15, 0x43, 0x58, {-4095: 0x880, -4094: 0x9c, -4080: 0x898, -4028: 0x86c}),
    "clang": (0x17, 0x46, 0xb2, {-4095: 0x92, -4094: 0x86, -4080: 0x7a, -4028: 0xa6}),
    "mingw": (0x29, 0x4b, 0x60, {}),
    "winclang": (0x17, 0x43, 0x425, {}),
}


def load(image, pc, prefix):
    data = image.block(pc, 7, b"CODE")[1]
    require(data[:3] == bytes.fromhex(prefix), f"expected a relative address at {pc:#x}")
    delta = displacement(data[3:])
    return pc + 7 + delta, delta % 2**64


def table(image, pc, platform, build, lo, size):
    register = "0d" if platform == "windows" else "15" if build == "gcc" else "35"
    addr, rel = load(image, pc, "48 8d " + register)
    code = block(image, pc, 16)
    data = block(image, addr, size * 4, b"DATA")
    raw = bytes.fromhex(data["raw"])
    rows = [addr + displacement(raw[i:i + 4]) for i in range(0, len(raw), 4)]
    return dict(code=code, table=data, rel=rel, start=lo, rows=rows)


def arm(image, platform, pc, label, calls):
    first = image.block(pc, 3, b"CODE")[1]
    moves = first in (bytes.fromhex("48 89 f2"), bytes.fromhex("49 89 d0"))
    before = 6 if moves else 0
    addr, rel = load(image, pc + before, "48 8d 15" if platform == "windows" else "48 8d 35")
    raw = label.encode("ascii") + b"\0"
    literal = block(image, addr, len(raw), b"DATA")
    require(bytes.fromhex(literal["raw"]) == raw, f"unexpected literal for {label}")
    head = block(image, pc, before + 7)
    branch = jump(image, pc + before + 7)
    setup = block(image, branch["to"], 0 if moves else 3)
    site = setup["pc"] + len(bytes.fromhex(setup["raw"]))
    require(site in calls, f"missing call at {site:#x}")
    return dict(head=head, moves=moves, rel=rel, literal=literal, branch=branch, setup=setup, site=calls[site])


def paths(image, record, platform, build, cases):
    start = record["entry"]
    first, second, miss, direct = LAYOUT[build]
    lo, size = (-125, 125) if platform == "linux" else (-4095, 74)
    tables = [table(image, start + first, platform, build, lo, size),
              table(image, start + second, platform, build, -3014, 15)]
    dest = {k: start + pc for k, pc in direct.items()}
    for t in tables:
        for i, where in enumerate(t["rows"]):
            key = t["start"] + i
            require(key not in dest, "overlapping dispatch cases")
            if where != start + miss:
                dest[key] = where
    require(set(dest) == set(dict(cases)), "wrong set of error numbers")
    calls = {c["pc"]: i for i, c in enumerate(record["calls"])}
    require(len(calls) == len(record["calls"]), "duplicate site")
    arms = [dict(key=k, label=name, **arm(image, platform, dest[k], name, calls)) for k, name in cases]
    require({a["site"] for a in arms} == set(calls.values()), "unaccounted copy site")
    return dict(build=build, entry=start, default=start + miss, tables=tables, arms=arms)


def inspect(item, row, record):
    image = Image(Path(record["image"]), item["platform"])
    result = paths(image, record, item["platform"], compiler(item, row), row["cases"])
    require(image.identity()["sha256"] == record["sha256"], "changed executable during path measurement")
    return result
