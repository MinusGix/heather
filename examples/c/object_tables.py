"""Propose offsets in a single x86-64 object. See object/tables.hthr and object/leaf.hthr.

The certificate checks the suggested directory, symbol and relocation
positions independently of this code. Every position refers to the same
complete input array. There are no per-section replacement byte strings.
"""

import struct

from coff_ranges import HEADER, SECTION, records
from read import Unsupported


def single(items):
    found = list(items)
    if len(found) != 1:
        raise Unsupported("expected exactly one matching table")
    return found[0]


def elf_headers(data):
    if not data.startswith(b"\x7fELF\x02\x01"):
        raise Unsupported("expected little-endian ELF64")
    start, stride, count, index = struct.unpack_from("<Q10xHHH", data, 40)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, start + stride * i) for i in range(count)]
    _, _, _, _, pos, size, *_ = rows[index]
    names = data[pos:pos + size]
    return rows, pos, names


def elf_names(rows):
    table = single(r for r in rows if r[1] == 2)
    strings = rows[table[6]]
    return table[4], table[5] // 24, strings[4], strings[5]


def elf(data, section=None):
    rows, pos, names = elf_headers(data)
    if section is None:
        i = single(i for i, r in enumerate(rows) if names[r[0]:].startswith(b".text\0"))
    else:
        i = section
        if not (0 < i < len(rows) and rows[i][1:4] == (1, 6, 0)):
            raise Unsupported(f"expected an ordinary executable ELF section at index {i}")
    patches = [r for r in rows if r[1] in (4, 9) and r[7] == i]
    rel, n = (0, 0)
    if patches:
        row = single(patches)
        rel, n = row[4], row[5] // 24
    return (i, pos + rows[i][0], rows[i][4], rows[i][5], *elf_names(rows), rel, n)


def coff_names(data):
    _, _, _, symbols, count, _, _ = HEADER.unpack_from(data)
    pool = symbols + 18 * count
    length, = struct.unpack_from("<I", data, pool)
    return symbols, count, pool, length


def coff(data, section=None):
    if section is None:
        sections, _, _ = records(data)
        i, start, size, reloc, changes = sections[b".text"]
    else:
        i = section
        _, count, _, _, _, optional, _ = HEADER.unpack_from(data)
        if not (0 < i <= count and optional == 0):
            raise Unsupported("expected an ordinary COFF section index")
        off = HEADER.size + (i - 1) * SECTION.size
        _, _, address, size, start, reloc, _, changes, _, flags = SECTION.unpack_from(data, off)
        if address or flags & 0x01001000 or flags & 0x20000020 != 0x20000020:
            raise Unsupported(f"expected ordinary executable COFF section at index {i}")
    return (i, 20 + (i - 1) * 40, start, size, *coff_names(data), reloc, changes)


def directory(target, data):
    try:
        positions = elf(data) if target == "linux" else coff(data)
    except (ValueError, struct.error, IndexError, KeyError) as exc:
        raise Unsupported(f"cannot identify the object tables: {exc}") from exc
    values = ", ".join(map(str, positions))
    return f"""    fn tables → Object::Tables {{ Object::Tables::mk({values}) }}

    theorem index: Object::Tables::read(abi, object, tables.index) = Some(tables) {{ Refl() }}

    theorem named: object.slice(tables.label, 6) = Some(b".text\\x00") {{ Refl() }}"""


def coff_tables(data):
    """Check intermediate tables once, even with many symbols in the same object."""
    from check import bytes_term

    offset, _, pool, size = coff(data)[4:8]
    rows = struct.iter_unpack("<IIIHHBB", data[offset:pool])
    terms = "\n".join(f"        ({', '.join(map(str, row))}, ())," for row in rows)
    return f"""{bytes_term("pool", data[pool:pool + size])}

    fn entries → List<Bytes::Row(Object::Coff::symbol)> {{ [
{terms}
    ] }}

    theorem names: object.slice(tables.names, tables.limit) = Some(pool) {{ Refl() }}

    theorem symbols: Bytes::read_rows(Object::Coff::symbol, tables.count)(object.drop(tables.syms)) = Some(entries) {{
        Refl()
    }}"""


def coff_position(name, start):
    return f"""    theorem found: Object::Coff::external(entries, pool, b"{name}", 0)
        = Some([Object::Coff::Entry::mk(tables.index, {start})]) {{ Refl() }}

    theorem position: tables.find(abi, object, b"{name}", instructions.len()) = Some({start}) {{
        tables.located(object, b"{name}", instructions.len(), {start}, pool, entries,
            names, symbols, found, Refl(), Refl())
    }}"""


def leaf(name, start, code, *, split_coff=None, shared_coff=False):
    if shared_coff:
        position = coff_position(name, start)
    elif split_coff is not None:
        position = coff_tables(split_coff) + "\n\n" + coff_position(name, start)
    else:
        position = f'    theorem position: tables.find(abi, object, b"{name}", instructions.len()) = Some({start}) {{ Refl() }}'
    return f"""    fn instructions → List<Byte> {{ {code} }}

{position}

    theorem relocations: tables.clear(abi, object, {start}, instructions.len()) = Some(true) {{ Refl() }}

    theorem contents: object.slice(tables.text + {start}, instructions.len()) = Some(instructions) {{ Refl() }}

    theorem present: Object::Leaf(abi, object, b"{name}", instructions) {{
        Object::Leaf::mk(tables, {start}, index, named, position, relocations, contents)
    }}"""


def packaged(name, part, code):
    return f"""    fn instructions → List<Byte> {{ {code} }}

    theorem position: Object::Coff::packaged(object, b"{name}", instructions.len())
        = Some(({part.section}, {part.offset})) {{ Refl() }}

    theorem contents: object.slice({part.offset}, instructions.len()) = Some(instructions) {{ Refl() }}

    theorem present: Object::Packaged(object, b"{name}", instructions) {{
        Object::Packaged::mk({part.section}, {part.offset}, position, contents)
    }}"""
