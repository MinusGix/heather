"""Reconstruct a linked instruction interval from the actual relocation table."""

from check import bytes_term
from k1 import require


def truth(value):
    return str(value).lower()


def values(rows):
    bindings = {}
    for row in rows:
        for v in row["relocation"]["values"]:
            key = v["symbol"], v["plt"]
            require(bindings.setdefault(key, v["address"]) == v["address"], "conflicting symbol addresses")
    terms = [f"Reloc::Value::mk({symbol}, {truth(plt)}, {dest})" for (symbol, plt), dest in sorted(bindings.items())]
    return f"""    fn values → List<Reloc::Value> {{ [{", ".join(terms)}] }}

    fn addresses → Reloc::Addresses {{ Reloc::lookup(values) }}"""


def field(row):
    a = row["addend"]
    addend = "None" if a is None else f"Some({a})"
    return f'Reloc::Field::mk({row["at"]}, {row["symbol"]}, {truth(row["plt"])}, {addend})'


def rebuild(row):
    changed, linked = row["relocation"], row["linked"]
    start, skip = row["start"], row["skip"]
    pos, n = row["offset"], row["length"]
    binding = "Binding::" + row["binding"]
    exact = truth(row["extent"] == "ELF symbol")
    entries = ", ".join(map(field, changed["fields"]))
    return f"""{bytes_term("before", bytes.fromhex(changed["before"]))}

    fn records → List<Reloc::Field> {{ [{entries}] }}

    fn interval → Reloc::Interval {{
        Reloc::Interval::mk({binding}, {start}, {skip}, {exact}, {pos}, {n}, {linked["text"]},
            {linked["address"]}, before, bytes, records)
    }}

    theorem position: tables.interval(abi, object, name, {binding}, {start}, {start + skip}, {n}, {exact})
        = Some(true) {{ Refl() }}

    theorem contents: object.slice({pos}, {n}) = Some(before) {{ Refl() }}

    theorem extracted: Reloc::fields(abi, tables, object, {start + skip}, {n}) = Some(records) {{ Refl() }}

    theorem rebuilt:
        Reloc::relocate({linked["text"]}, addresses, records, {start + skip}, before) = Some(bytes) {{ Refl() }}

    theorem matched: Reloc::Rebuilt(abi, object, name, interval, addresses) {{
        Reloc::Rebuilt::mk(tables, index, named, position, Refl(), Refl(), contents, extracted, rebuilt)
    }}"""


PROGRAM = """    theorem checked: Reloc::Decoded(abi, object, name, interval, addresses, features, lines) {
        Reloc::Decoded::mk(matched, assembled, decoded)
    }

    theorem program(
        own: Rights, bias: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own), held: own.Holds(bias + interval.pc, bytes),
    ): Program(own, bias + interval.pc, lines) {
        checked.program(bias := bias, sound, cpu, held)
    }"""
