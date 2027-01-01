"""Mutate object metadata while leaving all instructions intact."""

import struct

from check import bytes_term
import coff_ranges
from field_checks import refuses
from k1 import require
from object_tables import single


def changes(s):
    data, row = s.data, s.row
    section, label, _, _, syms, n, strings, size, _, _ = s.directory.tables
    name = row["name"].encode("ascii")
    if row["target"] == "linux":
        pool = data[strings:strings + size]
        where = single(k for k in range(syms, syms + n * 24, 24)
                       if pool.startswith(name + b"\0", struct.unpack_from("<I", data, k)[0]))
        yield "machine", 18, 1
        yield "execute", s.directory.header[6] + section * 64 + 8, 4
        yield "binding", where + 4, 0x10
        first = strings + struct.unpack_from("<I", data, where)[0]
    else:
        which = single(i for i, key, _, sec, kind, storage in coff_ranges.symbols(data, syms, n)
                       if sec == section and key == name and kind == 0x20 and storage in (2, 3))
        yield "machine", 0, 1
        yield "code", label + 36, 0x20
        yield "comdat", label + 37, 0x10
        yield "overflow", label + 39, 1
        yield "execute", label + 39, 0x20
        entry = syms + which * 18
        yield "binding", entry + 16, 1
        first = (strings + struct.unpack_from("<I", data, entry + 4)[0]
                 if data[entry:entry + 4] == bytes(4) else entry)
    # Cover the second 32-bit field when a COFF name fills all eight bytes.
    require(name and data[first:first + len(name)] == name, "could not locate the symbol name")
    yield "name", first + len(name) - 1, 1


def controls(out, samples, imports):
    parts = ["import self::objects;", imports]
    goals = []
    for s in samples:
        if not s.directory:
            continue
        r = s.row
        prefix, sym = "Lift::" + s.label, s.original
        parts.append("namespace C::Object::Altered::" + s.label + " {")
        for kind, pos, mask in changes(s):
            require(not r["offset"] <= pos < r["offset"] + r["length"], "overlapping code and metadata")
            copy = bytearray(s.data)
            copy[pos] ^= mask
            changed, bad = "file_" + kind, "wrong_" + kind + "_" + s.label
            parts.append(bytes_term(changed, copy))
            if kind in ("binding", "name"):
                at = r["start"] + r["skip"]
                exact = str(r["extent"] == "ELF symbol").lower()
                claim = (f'{prefix}::tables.interval({prefix}::abi, {changed}, {sym}::name, '
                         f'Binding::{r["binding"]}, {r["start"]}, {at}, {sym}::bytes.len(), {exact}) = Some(true)')
            else:
                claim = (f'Tables::read({prefix}::abi, {changed}, {prefix}::tables.index) = '
                         f'Some({prefix}::tables)')
            parts.append(f"    theorem {bad}: {claim} {{ Refl() }}")
            goals.append(bad)
        parts.append("}")
    if goals:
        errors = refuses(out / "wrong_directory.hthr", "\n\n".join(parts) + "\n", goals)
        require(all("proves an equality only when" in e for e in errors), errors)
        print("  rejected", len(goals), "metadata changes with identical code", flush=True)
    return goals
