"""Select source ranges and corresponding real x86-64 prefixes for the frame experiment."""

from pathlib import Path
import re

from k1 import require
from leaves import definition, offsets
from linked_image import Image
from read import invoke, sha256


PUT = "sqlite3Put4byte"
ENCODE = "walEncodeFrame"
WRITE = "walWriteOneFrame"

# Not a general C parser. Pin the release and require agreement with the
# compiler catalogue. A match can propose bytes but cannot establish a proof.
FUNCTION = re.compile(rb"static (?:void|int) (?P<name>sqlite3Put4byte|walEncodeFrame|walWriteOneFrame)"
                      rb"\([^(){};]*\)\s*\{.*?\n\}", re.S)
PAIR = re.compile(rb"sqlite3Put4byte\(&aFrame\[\d+\], \w+\);\s+sqlite3Put4byte\(&aFrame\[\d+\], \w+\);")
CALL = re.compile(rb"walEncodeFrame\(p->pWal, pPage->pgno, nTruncate, pData, aFrame\);")

# The constructor names are from C::SQLite::Form. Each is a proposal.
# The byte count includes the last store and excludes the next instruction.
CUTS = {
    ("linux", "gcc"): (ENCODE, "swaps", 14),
    ("mingw", "gcc"): (ENCODE, "swaps_win", 32),
    ("linux", "clang"): (WRITE, "bytes", 82),
    ("mingw", "clang"): (WRITE, "bytes_win", 89),
}


def selected(unit, expanded):
    require(sha256(expanded) == unit["input_sha256"], "changed expansion")
    index = offsets(unit, expanded, (FUNCTION,))
    records = {}
    for name in (PUT, ENCODE, WRITE):
        fn, = [f for f in unit["definitions"] if f["function"] == name]
        span = definition(fn, index)
        require(span is not None, f"no unique span for {name}")
        key, = [k for k in index if k[0] == name]
        require(index[key] == [tuple(span)], f"source range mismatch for {name}")
        records[name] = {"range": span, "line": key[1], "symbol": fn["symbol"]}
    for name, in_fn, pattern in (("pair", ENCODE, PAIR), ("call", WRITE, CALL)):
        start, stop = records[in_fn]["range"]
        match, = pattern.finditer(expanded, start, stop)
        records[name] = {"range": match.span(), "inside": in_fn}
    for record in records.values():
        record["sha256"] = sha256(expanded[slice(*record["range"])])
    return records


def object_bytes(path, symbol, name, length):
    # Check the .text section, local symbol and declared size where available.
    # Consult GNU tools only for the map. Read the bytes from the file.
    table = invoke(["objdump", "-h", path])
    section, = [line.split() for line in table.splitlines() if line.split()[1:2] == [b".text"]]
    size, start, _, offset = [int(v, 16) for v in section[2:6]]
    pos = symbol["offset"]
    require(symbol["binding"] == "t" and (symbol["size"] is None or length <= symbol["size"]),
            "unexpected enclosing symbol")
    require(start == 0 and 0 <= pos and pos + length <= size, "invalid object location")
    dump = invoke(["objdump", "-d", "-j", ".text", "--disassemble=" + name, path])
    found, = re.findall(rb"^([0-9a-f]+) <" + re.escape(name.encode()) + rb">:$", dump, re.M)
    require(int(found, 16) == pos, "object address differs between nm and objdump")
    # Conservatively include seven preceding bytes to catch an overlapping
    # 64-bit fixup that started before the cut.
    reloc = invoke(["objdump", "-r", "-j", ".text", path])
    places = re.findall(rb"^([a-f0-9]+)\s+\S+\s+", reloc, re.M)
    require(not any(pos - 7 <= int(x, 16) < pos + length for x in places), "relocation near prefix")
    data = path.read_bytes()
    at = offset + pos
    require(at + length <= len(data), "short object file")
    return at, data[at:at + length]


def listing(exe, addr, data):
    # Only presentation and a check that the boundary is between instructions.
    cmd = ["objdump", "-d", "-w", "-M", "intel", "--start-address=" + hex(addr),
           "--stop-address=" + hex(addr + len(data) + 15), exe]
    lines = invoke(cmd).decode().splitlines()
    rows, offset = [], 0
    for line in lines:
        match = re.fullmatch(r"\s*([0-9a-f]+):\t([ 0-9a-f]+)\t(.+)", line)
        if match:
            raw = bytes.fromhex(match[2])
            require(int(match[1], 16) == addr + offset, "unexpected disassembly address")
            if offset == len(data):
                return rows
            require(raw and data[offset:offset + len(raw)] == raw, "cut falls inside instruction or bytes differ")
            rows.append({"offset": offset, "hex": raw.hex(" "), "instruction": " ".join(match[3].split())})
            offset += len(raw)
    raise ValueError("missing end of prefix")


def measure(build, unit, expanded, report):
    records = selected(unit, expanded)
    name, form, n = CUTS[build.target, build.compiler]
    symbol = records[name]["symbol"]
    require(not records[PUT]["symbol"] and symbol, f"expected inlined {PUT} in {name}")
    path = Path(unit["object"])
    require(path == build.obj and sha256(path.read_bytes()) == unit["object_sha256"], "changed object")
    at, prefix = object_bytes(path, symbol, name, n)
    image = Image(build.exe, build.target)
    address = image.address(name)
    file_pos, linked = image.block(address, n, b"CODE")
    require(prefix == linked, "prefix changed at link")
    report.update({"profile": build.target, "mode": build.mode, "driver": build.compiler, "sources": records,
                   "expansion_sha256": unit["input_sha256"], "symbol": name, "form": form, "length": n,
                   "object_sha256": unit["object_sha256"], "object_offset": at,
                   "address": address, "linked_offset": file_pos, "bytes": linked.hex(),
                   "instructions": listing(build.exe, address, linked), "image": image.identity()})
    return report
