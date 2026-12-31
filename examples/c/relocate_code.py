"""Reconstruct a linked instruction interval from the actual relocation table."""

import struct

from check import bytes_term, literal
from k1 import require


def truth(value):
    return str(value).lower()


def indexed(row):
    return (row["abi"] == "windows" and "relocation" in row
            and row["relocation"]["table"][5] >= 160)


def directory(i, table, data):
    """Expose raw 18-byte rows, including auxiliary records, as intermediate claims."""
    _, _, _, _, start, n, pool, size, _, _ = table
    require(start + 18 * n <= len(data) and pool + size <= len(data), "truncated COFF directory")
    raw = struct.iter_unpack("<IIIHHBB", data[start:start + 18 * n])
    terms = ["(" + ", ".join(map(str, fields)) + ", ())" for fields in raw]
    rows = ",\n            ".join(terms)
    return f"""{bytes_term("strings" + str(i), data[pool:pool + size])}

    fn rows{i} → List<Bytes::Row(Coff::symbol)> {{
        [{rows}]
    }}

    theorem pool{i}: object.slice({pool}, {size}) = Some(strings{i}) {{ Refl() }}

    theorem symbols{i}: Bytes::read_rows(Coff::symbol, {n})(object.drop({start})) = Some(rows{i}) {{ Refl() }}

    fn inventory{i} → Coff::Directory(tables{i}, object) {{
        Coff::Directory::mk(strings{i}, rows{i}, pool{i}, symbols{i})
    }}"""


def position(row):
    if not indexed(row):
        return "Refl()"
    i, start, skip, length = (row[k] for k in ("section", "start", "skip", "length"))
    return (f'inventory{i}.position(name, Binding::{row["binding"]}, {start}, {start + skip}, {length}, '
            'Refl(), Refl())')


def sections(rows, data):
    seen = {}
    for row in rows:
        info = row["relocation"]
        i = row["section"]
        pair = info["section"], info["table"]
        require(i == pair[1][0], "different section index")
        if i in seen:
            require(seen[i] == pair, "inconsistent section")
            continue
        seen[i] = pair
        label = literal(pair[0].encode())
        values = ", ".join(map(str, pair[1]))
        yield f"""    fn label{i} → List<Byte> {{ {label} }}

    fn tables{i} → Object::Tables {{ Object::Tables::mk({values}) }}

    theorem index{i}: Reloc::directory(abi, object, {i}, label{i}.len()) = Some(tables{i}) {{ Refl() }}

    theorem named{i}: Reloc::title(abi, tables{i}, object, label{i}.len()) = Some(label{i}) {{ Refl() }}"""
        if indexed(row):
            yield directory(i, pair[1], data)


def values(rows):
    bindings = {}
    for row in rows:
        for v in row["relocation"]["values"]:
            key = v["symbol"], v["via"]
            require(bindings.setdefault(key, v["address"]) == v["address"], "conflicting symbol addresses")
    terms = [f"Reloc::Value::mk({symbol}, Reloc::Use::{via}, {dest})" for (symbol, via), dest in sorted(bindings.items())]
    return f"""    fn values → List<Reloc::Value> {{ [{", ".join(terms)}] }}

    fn addresses → Reloc::Addresses {{ Reloc::lookup(values) }}"""


def field(row):
    a = row["addend"]
    addend = "None" if a is None else f"Some({a})"
    return f'Reloc::Field::mk({row["at"]}, {row["symbol"]}, Reloc::Use::{row["via"]}, {addend})'


def rebuild(row):
    changed, linked = row["relocation"], row["linked"]
    i = row["section"]
    start, skip = row["start"], row["skip"]
    pos, n = row["offset"], row["length"]
    binding = "Binding::" + row["binding"]
    exact = truth(row["extent"] == "ELF symbol")
    entries = ", ".join(map(field, changed["fields"]))
    original = bytes.fromhex(changed["before"])
    fixed = bytearray(original)
    for at in changed["relaxed"]:
        fixed[at - start - skip - 2] = 0x8D
    opcodes = bytes_term("fixed", fixed) if fixed != original else "    fn fixed → List<Byte> { before }"
    return f"""{bytes_term("before", original)}

    fn relaxed → List<ℕ> {{ {changed["relaxed"]} }}

{opcodes}

    fn records → List<Reloc::Field> {{ [{entries}] }}

    fn interval → Reloc::Interval {{
        Reloc::Interval::mk({i}, label{i}, {binding}, {start}, {skip}, {exact}, {pos}, {n}, {linked["text"]},
            {linked["address"]}, before, relaxed, fixed, bytes, records)
    }}

    theorem position: tables{i}.interval(abi, object, name, {binding}, {start}, {start + skip}, {n}, {exact})
        = Some(true) {{ {position(row)} }}

    theorem contents: object.slice({pos}, {n}) = Some(before) {{ Refl() }}

    theorem extracted: Reloc::fields(abi, tables{i}, object, {start + skip}, {n}, relaxed) = Some(records) {{ Refl() }}

    theorem prepared: Reloc::prepare({start + skip}, records, relaxed, before) = Some(fixed) {{ Refl() }}

    theorem rebuilt:
        Reloc::relocate({linked["text"]}, addresses, records, {start + skip}, fixed) = Some(bytes) {{ Refl() }}

    theorem matched: Reloc::Rebuilt(abi, object, name, interval, addresses) {{
        Reloc::Rebuilt::mk(tables{i}, index{i}, named{i}, position, Refl(), Refl(), contents, extracted, prepared, rebuilt)
    }}"""


PROGRAM = """    theorem checked: Reloc::Decoded(abi, object, name, interval, addresses, features, lines) {
        Reloc::Decoded::mk(matched, assembled, decoded)
    }

    theorem program(
        own: Rights, bias: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own), held: own.Holds(bias + interval.pc, bytes),
    ): Program(own, bias + interval.pc, lines) {
        checked.program(bias := bias, sound, cpu, held)
    }

    theorem installed(
        own: Rights, bias: Linear, sound: Rights::Sound(own), cpu: CPU::Supports(features, own),
        loaded: Reloc::Installed(abi, object, interval.section, interval.label, interval.index(), interval.length,
            interval.text, addresses, interval.relaxed, own, bias),
    ): Program(own, bias + interval.pc, lines) {
        checked.from_object(sound, cpu, loaded)
    }"""
