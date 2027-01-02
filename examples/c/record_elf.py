"""Supply witnesses for the ELF parser and the two independent symbol lookups."""

from dataclasses import dataclass
import struct

from check import literal
from directory_proof import Elf, HEADER, SECTION, SYMBOL, csv, fields, little
from k1 import require
from object_tables import single


IMPORTS = """import examples::c::directory::segment;
import examples::c::directory::shared;
import examples::c::directory::offsets;
import native::elf::parse;
import std::data::list::mem;
import std::data::bytes;"""

PROGRAM = [4, 4] + [8] * 6


def number(value):
    # Preserve large GNU segment and section tags as little-endian digits.
    return str(value) if value < 65536 else little(value.to_bytes(4 if value < 2**32 else 8, "little"))


def term(kind, row):
    return f"Elf::Raw::{kind}::mk({csv(map(number, row))})"


def vector(kind, items):
    return "[\n        " + ",\n        ".join(term(kind, row) for row in items) + "\n    ]"


def checked(length, programs):
    result = "Refl()"
    for p in reversed(programs):
        row = term("Phdr", p)
        ok = "Refl()"
        if p[0] == 1:
            align = p[7]
            require(align and p[3] >= p[2], "expected nonnegative page delta")
            pages = (p[3] - p[2]) // align
            ok = (f"Directory::Elf64::loadable({length}, {row}, {align.bit_length()-1}, {pages}, "
                  "Refl(), Refl(), Refl(), Refl(), Refl())")
        result = f"Directory::Elf64::prepend({length}, {row}, {ok},\n        {result})"
    return result


@dataclass
class Symbols:
    elf: Elf
    tag: str
    kind: int
    table: tuple
    pool: tuple
    rows: list
    names: bytes

    @classmethod
    def inspect(cls, elf, tag, kind):
        table = single(row for row in elf.sections if row[1] == kind)
        pool = elf.sections[table[6]]
        rows = [struct.unpack_from("<IBBHQQ", elf.data, pos)
                for pos in range(table[4], table[4] + table[5], 24)]
        return cls(elf, tag, kind, table, pool, rows, elf.data[pool[4]:pool[4] + pool[5]])

    def witness(self):
        key = self.tag
        n = len(self.rows)
        return f"""    fn {key} → Elf::Raw::Shdr {{ {term("Shdr", self.table)} }}
    fn {key}_pool → List<u8> {{ {literal(self.names)} }}
    fn {key}_rows → List<Elf::Raw::Sym> {{ {vector("Sym", self.rows)} }}

{self.elf.block(key + "_data", "sym", SYMBOL, self.table[4], n)}

    theorem {key}_names: Directory::Elf64::Names(object, elf, {key}, {key}_pool) {{
        Directory::Elf64::Names::mk({term("Shdr", self.pool)}, Refl(), Refl(), Refl())
    }}

    theorem {key}_parsed: Elf::Raw::parse_symtab(object, {key}) = Some({key}_rows) {{
        Directory::Elf64::symbol_table(object, {key}, {n}, {key}_data,
            Refl(), Refl(), Refl(), Refl(), {key}_data_read)
    }}

    theorem {key}_symbols: Directory::Elf64::Symbols(object, elf, {self.kind}, {key}, {key}_rows) {{
        Directory::Elf64::Symbols::mk(Refl(), {key}_parsed)
    }}"""

    def lookup(self, name):
        label = literal(name.encode("ascii"))
        suffix = name.encode("ascii") + b"\0"
        offsets = [j for j in range(len(self.names)) if self.names.startswith(suffix, j)]
        symbol = term("Sym", single(row for row in self.rows if row[0] in offsets))
        key = self.tag
        return symbol, f"""{key}_symbols.public({label}, {symbol},
                {key}_names.position({key}_rows, {label}, {symbol}, [{csv(offsets)}], by decide, Refl(), Refl()),
                Directory::Elf64::global_function({symbol}, Refl(), Refl(), by decide))"""


def export(index, tag, name, regular, dynamic):
    entry, fixed = regular.lookup(name)
    _, public = dynamic.lookup(name)
    return f"""    theorem {tag}_public:
        Resolve::public_function(object, elf, {tag}.name) = Some({entry})
    {{
        Directory::Elf64::agreement(
            {fixed},
            {public}, Refl())
    }}

    theorem {tag}_exported: Library::Exported(object, elf, {index}, section, {tag}) {{
        Library::Exported::mk({entry}, {tag}_public, Refl(), Refl(), Refl(), Refl())
    }}"""


def declarations(data, labels):
    elf = Elf.inspect(data)
    h = elf.header
    require(h[9] == 56 and h[10] and h[11] == 64 and elf.sections, "expected ELF64 program and section tables")
    programs = [struct.unpack_from("<IIQQQQQQ", data, h[5] + i * 56) for i in range(h[10])]
    index = elf.tables[0]
    regular = Symbols.inspect(elf, "regular", 2)
    dynamic = Symbols.inspect(elf, "dynamic", 11)
    found = "\n\n".join(export(index, key, name, regular, dynamic) for key, name in labels.items())
    return f"""    fn hdr → Elf::Raw::Header {{ {term("Header", h)} }}
    fn segments → List<Elf::Raw::Phdr> {{ {vector("Phdr", programs)} }}
    fn sections → List<Elf::Raw::Shdr> {{ {vector("Shdr", elf.sections)} }}
    fn elf → Elf::Raw::RawElf {{ Elf::Raw::RawElf::mk(hdr, segments, sections) }}
    fn code → Elf::Raw::Shdr {{ {term("Shdr", elf.sections[index])} }}

    fn first → Directory::Fields(Elf::Raw::header_widths) {{ {fields(data[:64], HEADER)} }}

    theorem header: Elf::Raw::parse_header(object) = Some(hdr) {{
        Directory::Elf64::header(object, object.drop(64), first, hdr, Refl(), Refl(), Refl())
    }}

{elf.block("ph", "phdr", PROGRAM, h[5], len(programs))}

{elf.block("sh", "shdr", SECTION, h[6], len(elf.sections))}

    theorem length: object.len() = {len(data)} {{ Refl() }}

    theorem checks: segments.all(Elf::Raw::phdr_valid({len(data)})) = true {{
        {checked(len(data), programs)}
    }}

    theorem same_segments: Directory::Elf64::segments(ph) = segments {{ Refl() }}

    theorem program: Elf::Raw::parse_phdrs(object, hdr) = Some(segments) {{
        have ok: Directory::Elf64::segments(ph).all(Elf::Raw::phdr_valid(object.len())) = true :=
            {{ rw(same_segments, length); checks }};
        rw(-same_segments);
        Directory::Elf64::program_headers(object, hdr, ph, {len(programs)-1}, Refl(), Refl(), Refl(), ph_read, ok)
    }}

    theorem section_flags:
        (sections.all(Elf::Raw::shdr_valid({len(data)})) && Elf::Raw::shstr_xindex_ok({h[13]}, {len(elf.sections)}, sections)) = true
    {{
        Refl()
    }}

    theorem sections_read: Elf::Raw::parse_shdrs(object, hdr) = Some(sections) {{
        Directory::Elf64::section_headers(object, hdr, sh, {len(elf.sections)-1},
            Refl(), Refl(), Refl(), sh_read, section_flags)
    }}

    theorem parsed: Elf::Raw::parse_elf(object) = Some(elf) {{
        Directory::Elf64::indexed(object, hdr, segments, sections, header, program, sections_read)
    }}

{regular.witness()}

{dynamic.witness()}

    theorem text: Resolve::section(object, elf, {index}) = Some(code) {{ Refl() }}
    theorem loaded: Resolve::segment(object, elf, code) = Some(section.raw) {{ Refl() }}

{found}

    theorem intact: Library::SharedObject(object, section, outer, left, right) {{
        Library::SharedObject::mk(elf, parsed, {index}, code, text, Refl(), loaded,
            outer_exported, left_exported, right_exported)
    }}"""
