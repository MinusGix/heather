"""Propose offsets in a single x86-64 object. See object/tables.hthr and object/leaf.hthr.

The certificate checks the suggested directory, symbol and relocation
positions independently of this code. Every position refers to the same
complete input array. There are no per-section replacement byte strings.
"""

import struct

from coff_ranges import HEADER, records
from read import Unsupported


def single(items):
    found = list(items)
    if len(found) != 1:
        raise Unsupported("expected exactly one matching table")
    return found[0]


def elf(data):
    if not data.startswith(b"\x7fELF\x02\x01"):
        raise Unsupported("expected little-endian ELF64")
    start, stride, count, index = struct.unpack_from("<Q10xHHH", data, 40)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, start + stride * i) for i in range(count)]
    _, _, _, _, pos, size, *_ = rows[index]
    names = data[pos:pos + size]
    i = single(i for i, r in enumerate(rows) if names[r[0]:].startswith(b".text\0"))
    table = single(r for r in rows if r[1] == 2)
    strings = rows[table[6]]
    patches = [r for r in rows if r[1] in (4, 9) and r[7] == i]
    rel, n = (0, 0)
    if patches:
        row = single(patches)
        rel, n = row[4], row[5] // 24
    return (i, pos + rows[i][0], rows[i][4], rows[i][5], table[4], table[5] // 24, strings[4], strings[5], rel, n)


def coff(data):
    sections, _, _ = records(data)
    i, start, size, reloc, changes = sections[b".text"]
    _, _, _, symbols, count, _, _ = HEADER.unpack_from(data)
    pool = symbols + 18 * count
    length, = struct.unpack_from("<I", data, pool)
    return (i, 20 + (i - 1) * 40, start, size, symbols, count, pool, length, reloc, changes)


def directory(target, data):
    try:
        positions = elf(data) if target == "linux" else coff(data)
    except (ValueError, struct.error, IndexError, KeyError) as exc:
        raise Unsupported(f"cannot identify the object tables: {exc}") from exc
    values = ", ".join(map(str, positions))
    return f"""    fn tables → Object::Tables {{ Object::Tables::mk({values}) }}

    theorem index: Object::Tables::read(abi, object, tables.index) = Some(tables) {{ Refl() }}

    theorem named: object.slice(tables.label, 6) = Some(b".text\\x00") {{ Refl() }}"""


def leaf(name, start, code):
    return f"""    fn instructions → List<Byte> {{ {code} }}

    theorem position: tables.find(abi, object, b"{name}", instructions.len()) = Some({start}) {{ Refl() }}

    theorem relocations: tables.clear(abi, object, {start}, instructions.len()) = Some(true) {{ Refl() }}

    theorem contents: object.slice(tables.text + {start}, instructions.len()) = Some(instructions) {{ Refl() }}

    theorem present: Object::Leaf(abi, object, b"{name}", instructions) {{
        Object::Leaf::mk(tables, {start}, index, named, position, relocations, contents)
    }}"""
