"""Suggest field boundaries in the same file used by Tables.read and interval.

The numbers group the bytes for Directory::Block. Each column, width,
count, offset and summary is checked by the imported parser lemmas.
"""

from dataclasses import dataclass
import struct

from check import bytes_term
from k1 import require
import object_tables


def csv(values):
    return ", ".join(map(str, values))


def quoted(key, data):
    """Keep the literal file and name only short runs of bytes.

    During a drop or a field comparison the reference kernel can share
    each named part. The parser still takes one list including padding.
    """
    step = 64
    if len(data) <= step:
        return bytes_term(key, data)
    parts = {f"{key}_{i}": data[i:i + step] for i in range(0, len(data), step)}
    text = [bytes_term(name, block) for name, block in parts.items()]
    joined = " ++\n        ".join(parts)
    text.append(f"    fn {key} → List<Byte> {{\n        {joined}\n    }}")
    return "\n".join(text)


def fields(data, widths):
    require(len(data) == sum(widths), "incomplete directory row")
    parts = []
    for n in widths:
        parts.append("[" + csv(data[:n]) + "]")
        data = data[n:]
    return "(" + csv(parts) + ", ())"


def rows(data, start, widths, count):
    step = sum(widths)
    values = [fields(data[pos:pos + step], widths) for pos in range(start, start + count * step, step)]
    return "[\n        " + ",\n        ".join(values) + "\n    ]"


def tail(data, pos):
    return "[]" if pos == len(data) else f"object.drop({pos})"


HEADER = [1] * 9 + [7, 2, 2, 4, 8, 8, 8, 4, 2, 2, 2, 2, 2, 2]
SECTION = [4, 4, 8, 8, 8, 8, 4, 4, 8, 8]
SYMBOL = [4, 1, 1, 2, 8, 8]


class Directory:
    def file(self):
        return quoted("object", self.data)

    def patches(self):
        """Read the shared relocation table once, including unselected code."""
        start, count = self.tables[-2:]
        if not count:
            return ""
        ws, widths = self.patch_format
        end = start + count * sum(widths)
        return f"""

    fn patches → List<Directory::Fields({ws})> {{
        {rows(self.data, start, widths, count)}
    }}

    theorem patches_read: Bytes::read_rows({ws}, tables.changes)(object.drop(tables.rel)) =
        Some(Directory::Block::rows({ws}, patches)) {{
        Directory::Block::at_offset({ws}, object, tables.rel, tables.changes, patches,
            {tail(self.data, end)}, Refl(), Refl(), Refl())
    }}"""

    def clear(self):
        return "rw(Tables::clear, patches_read, Option::bind_ret_l); Refl()" if self.tables[-1] else "Refl()"


@dataclass
class Elf(Directory):
    data: bytes
    header: list
    sections: list
    tables: tuple

    imports = """import examples::c::directory::position;
import examples::c::directory::candidates;
import native::elf::parse;
import std::data::bytes;
"""
    patch_format = "Elf::Raw::rela_widths", [8, 4, 4, 8]

    @classmethod
    def inspect(cls, data):
        typ, machine, _, *rest = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
        hdr = [data[7], data[8], typ, machine, *rest]
        sections, _, _ = object_tables.elf_headers(data)
        return cls(data, hdr, sections, object_tables.elf(data))

    def block(self, name, kind, widths, start, count):
        end = start + count * sum(widths)
        ws = f"Elf::Raw::{kind}_widths"
        return f"""    fn {name} → List<Directory::Fields({ws})> {{
        {rows(self.data, start, widths, count)}
    }}

    theorem {name}_read: Elf::Raw::read_strided_rows({ws}, 0, {count})(object.drop({start})) =
        Some(Directory::Block::rows({ws}, {name})) {{
        Directory::Block::exact({ws}, object, {start}, {count}, {name}, {tail(self.data, end)},
            Refl(), Refl(), Refl())
    }}"""

    def table(self, kind):
        return object_tables.single(row for row in self.sections if row[1] == kind)

    def symbol(self, index):
        offset, count = self.tables[4:6]
        require(0 <= index < count, "symbol index outside the table")
        return struct.unpack_from("<IBBHQQ", self.data, offset + 24 * index)

    def relocations(self):
        i = self.tables[0]
        rela = object_tables.single(s for s in self.sections if s[1] == 4 and s[7] == i)
        r = f"Elf::Raw::Shdr::mk({csv(rela)})"
        t = f"Elf::Raw::Shdr::mk({csv(self.table(2))})"
        return (f"[{r}], tables.rel, tables.changes,\n"
                f"            Directory::Elf64::one(parsed, {r}, {t}, tables.changes, Refl(), Refl(), Refl()),\n"
                "            ")

    def declarations(self):
        proof = "text"
        extra = ""
        if self.tables[-1]:
            proof, extra = "with_patches", self.relocations()
        i, _, _, _, syms, n, strings, size, _, _ = self.tables
        start, count, labels = self.header[6], len(self.sections), self.header[13]
        slot = object_tables.single(i for i, r in enumerate(self.sections) if r[1] == 2)
        marks = (i, labels, slot, self.sections[slot][6])
        picked = ",\n            ".join("Elf::Raw::Shdr::mk(" + csv(self.sections[j]) + ")" for j in marks)
        return f"""    fn hdr → Elf::Raw::Header {{ Elf::Raw::Header::mk({csv(self.header)}) }}

    fn first → Directory::Fields(Elf::Raw::header_widths) {{ {fields(self.data[:64], HEADER)} }}

    theorem hdr_read: Elf::Raw::parse_header(object) = Some(hdr) {{
        Directory::Elf64::header(object, object.drop(64), first, hdr, Refl(), Refl(), Refl())
    }}

{self.block("sections", "shdr", SECTION, start, count)}

{self.block("symbols", "sym", SYMBOL, syms, n)}

    fn parsed → Elf::Raw::RawElf {{
        Elf::Raw::RawElf::mk(hdr, [], Directory::Elf64::sections(sections))
    }}

    theorem file_read: Elf::Raw::parse_elf(object) = Some(parsed) {{
        Directory::Elf64::parsed(object, hdr, Directory::Elf64::sections(sections), hdr_read, Refl(),
            Directory::Elf64::section_headers(object, hdr, sections, {count-1}, Refl(), Refl(), Refl(),
                sections_read, Refl()))
    }}

    theorem table_read: Elf::Raw::parse_symtab(object, Directory::Elf64::table({syms}, {n})) =
        Some(Directory::Elf64::symbols(symbols)) {{
        Directory::Elf64::table_rows(object, {syms}, {n}, symbols, Refl(), symbols_read)
    }}

{quoted("strings", self.data[strings:strings+size])}

    fn tables → Object::Tables {{ Object::Tables::mk({csv(self.tables)}) }}

    theorem table_ok: Tables::elf_directory(parsed, tables.index, 6) = Some(tables) {{
        Directory::Elf64::{proof}(parsed, tables.index,
            {picked},
            tables.count, {extra}Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl())
    }}

    theorem index: Object::Tables::read(abi, object, tables.index) = Some(tables) {{
        Directory::Elf64::directory(object, parsed, tables, file_read, table_ok)
    }}

    theorem named: object.slice(tables.label, 6) = Some(b".text\\x00") {{ Refl() }}"""

    def position(self, row):
        start, at = row["start"], row["start"] + row["skip"]
        exact = str(row["extent"] == "ELF symbol").lower()
        pos, size = self.tables[6:8]
        pool = self.data[pos:pos + size]
        key = row["name"].encode("ascii") + b"\0"
        found = [j for j in range(len(pool)) if pool.startswith(key, j)]
        offsets = csv(found)
        sym = object_tables.single(s for i in range(self.tables[5]) if (s := self.symbol(i))[0] in found)
        require(len(key) > 1, "empty symbol name")
        codes = " ++\n        ".join("[" + csv(pool[i:i + 64]) + "]" for i in range(0, len(pool), 64))
        search = f"""    fn codes → List<ℕ> {{
        {codes}
    }}

    theorem offsets: Names::points(strings, name, 0) = [{offsets}] {{
        Directory::offsets(strings, name, codes, {key[0]}, [{offsets}], Refl(), Refl(), Refl(), by decide, Refl())
    }}

"""
        return search, f"""
        Directory::Elf64::position(object, name, tables, Binding::{row["binding"]}, {start}, {at},
            bytes.len(), {exact}, strings, Directory::Elf64::symbols(symbols), [{offsets}],
            Refl(), Refl(), table_read, offsets,
            Directory::Elf64::function(tables, Directory::Elf64::symbols(symbols), [{offsets}],
                Binding::{row["binding"]}, {start}, {at}, bytes.len(), {exact},
                Elf::Raw::Sym::mk({csv(sym)}), Refl(), Refl(), Refl()))
    """


COFF_HEADER = [2, 2, 4, 4, 4, 2, 2]
COFF_SECTION = [8, 4, 4, 4, 4, 4, 4, 2, 2, 4]
COFF_SYMBOL = [4, 4, 4, 2, 2, 1, 1]


def little(data):
    return f"Octets::little([{csv(data)}])"


def digit(x, i):
    d = 1 << i
    q, r = divmod(x, d)
    k, b = divmod(q, 2)
    return (f"Directory::digit({x}, {i}, {d}, {q}, {r}, {k}, {b}, "
            "Refl(), Refl(), by decide, Refl(), by decide)")


@dataclass
class Coff(Directory):
    data: bytes
    tables: tuple

    imports = """import examples::c::directory::search;
import std::data::bytes;
"""
    patch_format = "Coff::relocation", [4, 4, 2]

    def declarations(self):
        i, pos, start, size, syms, n, strings, limit, rel, changes = self.tables
        _, count, _, _, _, _, attr = object_tables.HEADER.unpack_from(self.data)
        _, vsize, _, _, _, _, lines, _, nlines, _ = object_tables.SECTION.unpack_from(self.data, pos)
        flags = self.data[pos+36:pos+40]
        stamp = little(self.data[4:8])
        return f"""    fn first → Directory::Fields(Coff::header) {{
        {fields(self.data[:20], COFF_HEADER)}
    }}

    fn sections → List<Directory::Fields(Coff::section)> {{
        {rows(self.data, 20, COFF_SECTION, count)}
    }}

    theorem hdr_read: Bytes::read_row(Coff::header)(object) =
        Some((Directory::row(Coff::header, first), object.drop(20))) {{
        Directory::Win64::header(object, first, Refl(), Refl())
    }}

    theorem sections_read: Bytes::read_rows(Coff::section, {count})(object.drop(20)) =
        Some(Directory::Block::rows(Coff::section, sections)) {{
        Directory::Block::at_offset(Coff::section, object, 20, {count}, sections,
            object.drop({20 + count * 40}), Refl(), Refl(), Refl())
    }}

    fn symbols → List<Directory::Fields(Coff::symbol)> {{
        {rows(self.data, syms, COFF_SYMBOL, n)}
    }}

    theorem good_symbols: Directory::Block::good(Coff::symbol, symbols) = true {{ Refl() }}

    theorem table_read: Bytes::read_rows(Coff::symbol, {n})(object.drop({syms})) =
        Some(Directory::Block::rows(Coff::symbol, symbols)) {{
        Directory::Block::at_offset(Coff::symbol, object, {syms}, {n}, symbols,
            object.drop({strings}), good_symbols, Refl(), Refl())
    }}

{quoted("strings", self.data[strings:strings+limit])}

    theorem flags_ok: Coff::regular_code({little(flags)}) = true {{
        Directory::executable({csv(flags)}, by decide, by decide, by decide,
            {digit(flags[0], 5)},
            {digit(flags[1], 4)},
            {digit(flags[3], 0)},
            {digit(flags[3], 5)})
    }}

    fn tables → Object::Tables {{ Object::Tables::mk({csv(self.tables)}) }}

    theorem index: Object::Tables::read(abi, object, tables.index) = Some(tables) {{
        Directory::Win64::directory(object, {i}, {count}, {stamp}, {syms}, {n}, {attr}, {limit},
            Directory::Block::rows(Coff::section, sections), object.drop({strings+4}),
            {vsize}, {size}, {start}, {rel}, {lines}, {changes}, {nlines}, {little(flags)},
            hdr_read, Refl(), sections_read, Refl(), Refl(), Refl(), Refl(), flags_ok, Refl(), Refl())
    }}

    theorem named: object.slice(tables.label, 6) = Some(b".text\\x00") {{ Refl() }}"""

    def position(self, row):
        # No function size in an ordinary COFF symbol. The existing
        # search checks auxiliary records and the next symbol boundary.
        start, at = row["start"], row["start"] + row["skip"]
        return "", f"""
        Directory::Win64::position(object, name, tables, Binding::{row["binding"]}, {start}, {at},
            bytes.len(), strings, symbols, Refl(), Refl(), table_read, good_symbols, Refl())
    """


def for_object(row, data):
    if "relocation" in row or row["extent"] == "NODUPLICATES contribution":
        return None
    if row["target"] == "linux":
        elf = Elf.inspect(data)
        # A different function can have relocations in the same .text
        # section. with_patches checks the directory and Tables.clear
        # still has to prove every patch misses the selected interval.
        if elf.header[10] == 0 and elf.header[11] == 64 and elf.sections:
            return elf
    else:
        return Coff(data, object_tables.coff(data))
    return None
