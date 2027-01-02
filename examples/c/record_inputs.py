"""Rebuild a caller's text from its relocatable object, including both references."""

from pathlib import Path

from check import literal
from directory_proof import Coff, Elf, csv, rows
from k1 import require
import object_tables
from read import sha256
from record_images import packed
from record_link_proof import routine
import relocate


IMPORTS = """import examples::c::two_calls::original;
import examples::c::tactic::placed;
import examples::c::decode::block;
import examples::c::directory::file;
import examples::c::directory::external;
import examples::c::directory::candidates;
import examples::c::directory::imports;
import examples::c::directory::dynamic;
import native::elf::parse;
import std::core::option;
import std::data::bytes;
import std::data::list::list;
import std::data::list::window;
import std::word;
import x86::Thread::Path;
import x86::Thread::Pieces;
import x86::Thread::Placed;"""

NAMESPACE = "C::Object::Inputs::"


def coff_name(prover, index, name):
    start = prover.tables[4] + 18 * index
    raw = prover.data[start:start + 18]
    kind = int.from_bytes(raw[14:16], "little")
    return f"""Directory::Win64::undefined(object, interval, tables, {index}, {name}, strings, symbols,
            [{csv(raw[:4])}], [{csv(raw[4:8])}], {kind}, reloc_index, table_read, Refl(), Refl(),
            Refl(), Refl(), Refl(), Refl())"""


def elf_name(prover, index, name):
    sym = prover.symbol(index)
    return f"""Directory::Elf64::undefined(object, interval, {index}, {name}, parsed, symbol_table,
            Directory::Elf64::symbols(symbols), Elf::Raw::Sym::mk({csv(sym)}), {sym[1] & 15},
            file_read, Refl(), parsed_symbols, Refl(), Refl(), Refl(), by decide, Refl())"""


def relocations(elf):
    count, start, changes = elf.tables[5], *elf.tables[8:]
    return f"""
    fn symbol_table → Elf::Raw::Shdr {{ Elf::Raw::Shdr::mk({csv(elf.table(2))}) }}

    theorem parsed_symbols: Elf::Raw::parse_symtab(object, symbol_table) =
        Some(Directory::Elf64::symbols(symbols)) {{
        Directory::Elf64::symbol_table(object, symbol_table, {count}, symbols,
            Refl(), Refl(), Refl(), Refl(), symbols_read)
    }}

    fn patch_rows → List<Directory::Fields(Elf::Raw::rela_widths)> {{
        {rows(elf.data, start, [8, 4, 4, 8], changes)}
    }}

    theorem entries: Bytes::read_rows(Elf::Raw::rela_widths, {changes})(object.drop({start})) =
        Some(Directory::Block::rows(Elf::Raw::rela_widths, patch_rows))
    {{
        Directory::Block::at_offset(Elf::Raw::rela_widths, object, {start}, {changes}, patch_rows,
            object.drop({start + 24*changes}), Refl(), Refl(), Refl())
    }}
"""


def steps(entry, records, targets, after, linux):
    adjust = "Some(bv(Reloc::minus_four, 64))" if linux else "None"
    method = "elf" if linux else "coff"
    words, tail = [], []
    previous = 0
    for i, (row, target) in enumerate(zip(records, targets, strict=True)):
        pos = row["at"]
        dist = target.dest - (entry + pos + 4)
        digits = after[pos:pos + 4]
        remaining = literal(after[pos + 4:])
        words.append(f"""    fn f{i} → Reloc::Field {{
        Reloc::Field::mk({pos}, {row["symbol"]}, Reloc::Use::{row["via"]}, {adjust})
    }}

    theorem word{i}: f{i}.word(bv({entry}, 64), addresses, 0) = Some(bv({dist}, 32)) {{
        f{i}.direct({entry}, addresses, {target.dest}, {dist}, Refl(), f{i}.{method}(Refl()), Refl(), by decide)
    }}

    theorem encode{i}: Bytes::write_le(4)({dist}) = {literal(digits)} {{
        Directory::Win64::write([{csv(digits)}], Refl())
    }}""")
        src = f"before.drop({previous})" if i else "before"
        result = literal(after[previous:]) if i else "bytes"
        names = csv(f"f{n}" for n in range(i, len(records)))
        rest = f"step{i+1}" if i + 1 < len(records) else "Refl()"
        tail.append(f"""    theorem step{i}: Reloc::apply_fields(bv({entry}, 64), addresses,
        [{names}], {previous}, {src}) = Some({result})
    {{
        Reloc::replace({dist}, {pos - previous}, {literal(digits)}, {remaining},
            Refl(), Refl(), word{i}, by decide, encode{i}, {rest}, Refl())
    }}""")
        previous = pos + 4
    return "\n\n".join(words + tail[::-1])


def declarations(ns, raw, labels, r, after, linux):
    obj = Elf.inspect(raw) if linux else Coff(raw, object_tables.coff(raw))
    table = obj.tables
    index, _, start = table[:3]
    n = r.last.next
    before = raw[start:start + n]
    entries = relocate.records("linux" if linux else "windows", raw, table)
    targets = r.first, r.last
    values = csv(f'Reloc::Value::mk({edge.symbol}, Reloc::Use::{row["via"]}, {edge.dest})'
                 for edge, row in zip(targets, entries, strict=True))
    search, pos = obj.position(dict(name=labels[0], binding="external", start=0, skip=0,
                                    extent="ELF symbol" if linux else "COFF interval"))
    key = "sysv" if linux else "windows"
    exact = str(linux).lower()
    label, left, right = (literal(s.encode("ascii")) for s in labels)
    extra = relocations(obj) if linux else ""
    directory = "index" if linux else "Directory::Win64::relocatable(object, tables.index, label.len(), tables, index)"
    fields = (f"""Directory::Elf64::records(tables, object, 0, {n},
            Directory::Block::rows(Elf::Raw::rela_widths, patch_rows), records, Refl(), entries, Refl(), Refl())"""
              if linux else "Refl()")
    symbol = elf_name if linux else coff_name
    return f"""namespace {ns} {{
    fn abi → Target {{ Target::{key} }}
    fn raw → List<ℕ> {{
        {packed(raw)}
    }}
    fn object → List<u8> {{ Directory::pack(raw) }}
    theorem recover: object.map(λ b => b.to_nat()) = raw {{ Directory::unpack(raw, Refl()) }}
    fn name → List<u8> {{ {label} }}
    fn bytes → List<u8> {{ {literal(after)} }}

{obj.declarations()}
{extra}
    fn label → List<u8> {{ b".text" }}
    theorem reloc_index: Reloc::directory(abi, object, tables.index, label.len()) = Some(tables) {{
        {directory}
    }}
    theorem title: Reloc::title(abi, tables, object, label.len()) = Some(label) {{ Refl() }}

    fn addresses → Reloc::Addresses {{ Reloc::lookup([{values}]) }}
    fn before → List<u8> {{ {literal(before)} }}

{steps(r.entry, entries, targets, after, linux)}

    fn records → List<Reloc::Field> {{ [f0, f1] }}
    fn interval → Reloc::Interval {{
        Reloc::Interval::mk({index}, label, Binding::external, 0, 0, {exact}, {start}, {n}, {r.entry},
            {r.entry}, before, [], before, bytes, records)
    }}

{search}    theorem position: tables.interval(abi, object, name, Binding::external, 0, 0, {n}, {exact})
        = Some(true) {{ {pos} }}
    theorem extracted: Reloc::fields(abi, tables, object, 0, {n}, []) = Some(records) {{
        {fields}
    }}
    theorem rebuilt: Reloc::relocate({r.entry}, addresses, records, 0, before) = Some(bytes) {{
        Reloc::in_order({r.entry}, addresses, records, [f0, f1], 0, before, bytes, Refl(), step0)
    }}
    theorem matched: Reloc::Rebuilt(abi, object, name, interval, addresses) {{
        Reloc::Rebuilt::mk(tables, reloc_index, title, position, Refl(), Linear::plus_zero(bv({r.entry}, 64)).symm,
            Refl(), extracted, Refl(), rebuilt)
    }}

    theorem left: Reloc::undefined(abi, object, interval, {r.first.symbol}) = Some({left}) {{
        {symbol(obj, r.first.symbol, left)}
    }}
    theorem right: Reloc::undefined(abi, object, interval, {r.last.symbol}) = Some({right}) {{
        {symbol(obj, r.last.symbol, right)}
    }}

{routine("caller", r)}

    theorem original: TwoCalls::Original(caller, object, name, {left}, {right}, {r.entry}) {{
        TwoCalls::Original::mk(interval, addresses, Reloc::Decoded::mk(matched, Refl(), caller_decoded),
            Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(),
            Reloc::BindingAt::mk(by decide, Refl(), left, Refl(), Refl()),
            Reloc::BindingAt::mk(by decide, Refl(), right, Refl(), Refl()))
    }}
}}"""


def proof(labels, items, objects):
    seen, links = {}, {}
    units = [IMPORTS]
    roots = ["C::Object::TwoCalls::Original::changes"]
    for (model, i, image, r, _, _), obj in zip(items, objects, strict=True):
        raw = Path(obj["path"]).read_bytes()
        require(sha256(raw) == obj["sha256"], "changed caller object")
        offset = r.entry - image["start"]
        after = bytes.fromhex(image["text"])[offset:offset + r.last.next]
        key = model, raw, r, after
        if key not in seen:
            namespace = NAMESPACE + "Caller" + str(i)
            seen[key] = namespace
            units.append(declarations(namespace, raw, labels, r, after, model == "lp64"))
            roots.extend((namespace + "::recover", namespace + "::original"))
        links[i] = seen[key]
    return "\n\n".join(units) + "\n", roots, links
