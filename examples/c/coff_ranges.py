"""Measure x64 COFF text using unwind entries or known, checked leaves.

A RUNTIME_FUNCTION describes a range to unwind. It can cover only part of a
function. Never extend it to the next symbol, add cold sections, or treat a
range measurement as a proof of instruction semantics.
"""

from struct import Struct

from read import sha256


HEADER = Struct("<HHIIIHH")
SECTION = Struct("<8sIIIIIIHHI")
SYMBOL = Struct("<8sIhHBB")
RELOC = Struct("<IIH")
FUNCTION = Struct("<III")
WORD = Struct("<I")
# Exact instruction lengths through ret in object/constant, literal and pointer.
LEAVES = {"constant body": 6, "literal body": 8, "pointer get": 4, "pointer set": 4}


def checked_slice(data, pos, size):
    if pos < 0 or pos + size > len(data):
        raise ValueError("COFF table or section out of bounds")
    return data[pos:pos + size]


def records(data):
    """Read the simple object layout emitted by the two MinGW builds."""
    machine, count, _, table, nsyms, optional, _ = HEADER.unpack(checked_slice(data, 0, HEADER.size))
    if (machine != 0x8664 or optional or not count
            or not HEADER.size + count * SECTION.size <= table <= len(data)):
        raise ValueError("expected an ordinary AMD64 COFF object")
    sections = {}
    for i in range(count):
        pos = HEADER.size + SECTION.size * i
        raw, _, addr, length, off, reloc, _, nrel, _, flags = SECTION.unpack_from(data, pos)
        name = raw.rstrip(b"\0")
        if name not in (b".text", b".xdata", b".pdata"):
            continue
        if name in sections or addr or (length and (not off or off + length > table)):
            raise ValueError(f"unexpected COFF section {name!r}")
        if name == b".text" and not (flags & 0x20000000):
            raise ValueError("expected executable .text")
        sections[name] = i + 1, off, length, reloc, nrel

    strings = table + nsyms * SYMBOL.size
    size, = WORD.unpack(checked_slice(data, strings, WORD.size))
    pool = checked_slice(data, strings, size)
    refs, functions = {}, {}
    i = 0
    while i < nsyms:
        raw, start, section, kind, storage, aux = SYMBOL.unpack_from(data, table + i * SYMBOL.size)
        if raw[:4] == bytes(4):
            pos, = WORD.unpack_from(raw, 4)
            end = pool.find(b"\0", pos)
            if pos < 4 or end < 0:
                raise ValueError("invalid COFF long name")
            name = pool[pos:end]
        else:
            name = raw.rstrip(b"\0")
        if (storage == 3 and not kind and not start and name in sections
                and section == sections[name][0]):
            refs[i] = name
        if (storage in (2, 3) and kind == 0x20 and b".text" in sections
                and section == sections[b".text"][0]):
            if name in functions:
                raise ValueError(f"duplicate COFF function {name!r}")
            functions[name] = start
        i += aux + 1
    if i != nsyms:
        raise ValueError("truncated auxiliary symbols")
    return sections, refs, functions


def unwind(data, sections, refs):
    if b".pdata" not in sections or not sections[b".pdata"][2]:
        return {}
    if b".text" not in sections or b".xdata" not in sections:
        raise ValueError("missing target of .pdata")
    _, off, length, reloc, count = sections[b".pdata"]
    if length % FUNCTION.size or not reloc or count != length // 4 or count == 0xffff:
        raise ValueError("unsupported .pdata table")
    # All three addresses must be section-relative addends with
    # IMAGE_REL_AMD64_ADDR32NB relocations against the right sections.
    targets = {}
    for pos, index, kind in RELOC.iter_unpack(checked_slice(data, reloc, RELOC.size * count)):
        if pos in targets or kind != 3:
            raise ValueError("unexpected .pdata relocation")
        targets[pos] = refs.get(index)
    ranges = {}
    previous = 0
    for pos in range(0, length, FUNCTION.size):
        if [targets.get(pos + k) for k in (0, 4, 8)] != [b".text", b".text", b".xdata"]:
            raise ValueError("unsupported .pdata relocation targets")
        start, end, info = FUNCTION.unpack_from(data, off + pos)
        if not (previous <= start < end <= sections[b".text"][2] and info + 4 <= sections[b".xdata"][2]):
            raise ValueError("unexpected unwind range")
        ranges[start] = end - start
        previous = end
    return ranges


def measure(unit, data):
    sections, refs, functions = records(data)
    ranges = unwind(data, sections, refs)
    for fn in unit["definitions"]:
        symbol = fn["symbol"]
        if not symbol:
            continue
        start = functions.get(fn["function"].encode())
        if start is None:
            continue
        if start != symbol["offset"]:
            raise ValueError("COFF start disagrees with nm")
        length = ranges.get(start)
        basis = ".pdata"
        certificate = fn.get("certificate", {})
        leaf = LEAVES.get(certificate.get("kind"))
        if certificate.get("kind") in ("field body", "converted body"):
            leaf = certificate["code_bytes"]
        if leaf:
            if length is not None and length != leaf:
                raise ValueError("checked leaf and unwind range disagree")
            basis = ".pdata+proof" if length else "proof"
            length = leaf
        if not length:
            continue
        _, offset, size, _, _ = sections[b".text"]
        if start + length > size:
            raise ValueError("COFF range extends past .text")
        pos = offset + start
        symbol.update(section=".text", file_offset=pos, size=length, basis=basis,
                      raw_sha256=sha256(data[pos:pos + length]))
