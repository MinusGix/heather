"""Select the actual load-time data fixup for a local function pointer.

The image layout and selection are link observations. Heather checks
the resulting data word, the selected record (or PE page), and both
object relocations. Its memory theorem has an explicit loader premise.
"""

from pathlib import Path
import struct

from check import literal
import coff_ranges
from k1 import require
from object_tables import elf_headers, single
from read import sha256


def take(data, offset, size):
    require(0 <= offset <= offset + size <= len(data), "linked data out of range")
    return data[offset:offset + size]


def elf(image, site):
    data = image.payload
    require(data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", data, 16) == (3, 62),
            "expected a position-independent x86-64 ELF image")
    start, width, n = struct.unpack_from("<Q14xHH", data, 32)
    require(width == 56, "unexpected ELF program header size")
    segments = list(struct.iter_unpack("<IIQQQQQQ", take(data, start, n * width)))

    def read(address, size):
        offset = single(off + address - va for kind, flags, off, va, _, length, *_ in segments
                        if kind == 1 and flags & 4 and va <= address and address + size <= va + length)
        return offset, take(data, offset, size)

    require(any(kind == 0x6474e552 and va <= site and site + 8 <= va + size
                for kind, _, _, va, _, _, size, _ in segments), "pointer is outside GNU_RELRO")
    pos, va, length = single((s[2], s[3], s[5]) for s in segments if s[0] == 2)
    dyn, table = read(va, length)
    require(dyn == pos, "PT_DYNAMIC file offset mismatch")
    entries = []
    for tag, value in struct.iter_unpack("<QQ", table):
        if not tag:
            break
        entries.append((tag, value))
    else:
        raise ValueError("unterminated dynamic table")

    def field(key):
        return single(value for tag, value in entries if tag == key)

    require(field(9) == 24 and field(8) % 24 == 0, "expected 24-byte RELA entries")
    rel, rows = read(field(7), field(8))
    hits = []
    for i, (addr, kind, symbol, addend) in enumerate(struct.iter_unpack("<QIIQ", rows)):
        # A COPY at a higher address cannot affect any byte of the slot.
        require(kind in (1, 6, 8) or (kind == 5 and addr >= site + 8), "unsupported nearby dynamic relocation")
        if addr < site + 8 and site < addr + 8:
            require((addr, kind, symbol) == (site, 8, 0), "unexpected relocation in pointer slot")
            hits.append((rel + i * 24, addend))
    at, dest = single(hits)
    offset, word = read(site, 8)
    require(int.from_bytes(word, "little") == dest, "slot and RELA addend differ")
    return 0, at, take(data, at, 24), offset, word


def pe(image, site):
    data = image.payload
    require(data[:2] == b"MZ", "expected DOS signature")
    start, = struct.unpack_from("<I", data, 60)
    require(take(data, start, 4) == b"PE\0\0", "bad PE signature")
    machine, _, _, _, _, length, flags = coff_ranges.HEADER.unpack_from(data, start + 4)
    header = take(data, start + 24, length)
    require(machine == 0x8664 and not flags & 1 and header[:2] == b"\x0b\x02" and length >= 160,
            "expected PE32+ with base relocations")
    base, = struct.unpack_from("<Q", header, 24)
    count, = struct.unpack_from("<I", header, 108)
    require(count >= 6 and 112 + count * 8 <= length, "missing PE base relocation directory")
    rva, size = struct.unpack_from("<II", header, 112 + 5 * 8)
    offset, rows = image.block(base + rva, size, b"DATA")
    i = 0
    pages, hits = set(), []
    while i < size:
        page, width = struct.unpack("<II", take(rows, i, 8))
        require(width >= 8 and width % 4 == 0 and page % 4096 == 0 and page not in pages, "bad .reloc page")
        pages.add(page)
        row = take(rows, i, width)
        for (item,) in struct.iter_unpack("<H", row[8:]):
            kind, low = divmod(item, 4096)
            if kind == 0:
                continue
            require(kind == 10 and low + 8 <= 4096, "unsupported PE base relocation")
            addr = base + page + low
            if addr < site + 8 and site < addr + 8:
                require(addr == site, "overlapping PE relocation")
                hits.append((offset + i, row))
        i += width
    at, block = single(hits)
    pos, word = image.block(site, 8, b"DATA")
    return base, at, block, pos, word


def section(row):
    data = Path(row["file"]).read_bytes()
    require(sha256(data) == row["object_sha256"], "constant belongs to a different object")
    if row["abi"] == "windows":
        n = coff_ranges.HEADER.unpack_from(data)[1]
        key = b".rdata"
        entries = [coff_ranges.SECTION.unpack_from(data, 20 + 40 * i) for i in range(n)]
        return key.decode(), single(i + 1 for i, item in enumerate(entries) if item[0].rstrip(b"\0") == key)
    headers, _, names = elf_headers(data)
    key = b".data.rel.ro.local"
    return key.decode(), single(i for i, h in enumerate(headers) if names[h[0]:].startswith(key + b"\0"))


def observe(row, image, end, dest):
    """Select the final four bytes of a RIP-relative pointer load."""
    index, f = single((i, f) for i, f in enumerate(row["relocation"]["fields"])
                      if f["at"] == row["start"] + end - 4 and f["via"] == "direct")
    value = single(v for v in row["relocation"]["values"] if v["symbol"] == f["symbol"] and v["via"] == "direct")
    name, sec = section(row)
    require(value["name"] == value["section"] == name, "load does not refer to the constant section")
    disp, = struct.unpack_from("<i", bytes.fromhex(row["linked"]["bytes"]), end - 4)
    site = row["linked"]["address"] + end + disp
    require(site >= value["address"], "load before the constant contribution")
    base, at, record, offset, word = (pe if row["abi"] == "windows" else elf)(image, site)
    require(int.from_bytes(word, "little") == dest and image.identity()["sha256"] == row["linked"]["sha256"],
            "unexpected function address or linked file")
    return dict(section=sec, origin=value["address"], start=site - value["address"], symbol=f["symbol"],
                index=index, at=end - 4, site=site, base=base, file_offset=offset, bytes=word.hex(),
                fixup_offset=at, record=record.hex())


def terms(x):
    slot = f"Reloc::Constant::mk({x['section']}, {x['start']}, bv({x['origin']}, 64))"
    fix = (f"Reloc::Fix::mk({x['base']}, {x['site']}, {literal(bytes.fromhex(x['record']))}, "
           f"{literal(bytes.fromhex(x['bytes']))})")
    return slot, fix
