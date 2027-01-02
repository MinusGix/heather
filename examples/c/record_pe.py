"""Propose a PE32+ layout. Heather reads each section and every named export."""

import struct

from check import literal
from directory_proof import COFF_SECTION, fields
from pe_exports import Region, read_image


IMPORTS = """import examples::c::directory::section;
import std::data::bytes;"""


def region(data, pos):
    size, rva, raw, start = struct.unpack_from("<IIII", data, pos + 8)
    return Region(rva, size, start, raw)


def sector(data, pos, key, slot, name, bits):
    row = region(data, pos)
    digits = fields(data[pos:pos + 40], COFF_SECTION)
    tail = f"object.drop({pos + 40})"
    return f"""    fn {key}_digits → Directory::Fields(Dll::Section::fields) {{ {digits} }}

    theorem {key}: Dll::Section::read(object, {pos}, {name}, Dll::{bits}) = Some({slot}) {{
        Directory::section(object, {pos}, {name}, Dll::{bits}, {slot}, {tail},
            {row.rva // 4096}, {row.offset // 512}, {row.raw // 512},
            Directory::read_at(object, {pos}, Dll::Section::fields, {key}_digits, {tail}, Refl(), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl())
    }}"""


def declarations(data, labels):
    im, entries, _, _ = read_image(data, list(labels.values()))
    pe, = struct.unpack_from("<I", data, 60)
    stamp, = struct.unpack_from("<I", data, pe + 8)
    limit, prefix = struct.unpack_from("<II", data, pe + 24 + 56)
    start = pe + 264
    extra = region(data, start + 80)
    widths = [4, 2, 2, 4, 4, 4, 2, 2]
    coff = fields(data[pe:pe+24], widths)
    rows = ",\n        ".join(f'Dll::Export::mk({literal(name.encode("ascii"))}, {addr})'
                             for name, addr in entries.items())
    image = "Dll::" + im.replace("Section::", "Dll::Section::")
    return f"""    fn image → Dll::Image {{ {image} }}
    fn layout → Dll::Layout {{
        Dll::Layout::mk({pe}, {stamp}, {prefix // 512}, {limit // 4096}, Dll::{extra.term()})
    }}

    theorem headers: Dll::Headers(object, layout) {{
        Dll::Headers::mk(Refl(), Refl(), Refl(),
            Directory::read_at(object, {pe}, {widths}, {coff}, object.drop({pe+24}), Refl(), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl(), Refl())
    }}

    theorem directories: Dll::Directories(object, layout, image) {{
        Dll::Directories::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl())
    }}

{sector(data, start, "code", "image.text", "Coff::text_label", "executable")}

{sector(data, start + 40, "data", "image.data", "Dll::data_label", "readonly")}

{sector(data, start + 80, "exceptions", "layout.exceptions", "Dll::exception_label", "readonly")}

    theorem sections: Dll::Sections(object, layout, image) {{
        Dll::Sections::mk(code, data, exceptions, Refl(), Refl(), Refl())
    }}

    theorem loaded: image.text.view(object, section.pc, image.text.size) = Some(section.raw) {{ Refl() }}

    fn rows → List<Dll::Export> {{
        [{rows}]
    }}

    theorem exported: image.exports(object) = Some(rows) {{ Refl() }}

    theorem intact: Library::DynamicLibrary(object, section, outer, left, right) {{
        Library::DynamicLibrary::mk(layout, image, headers, directories, sections, Refl(), loaded, rows, exported,
            Library::NamedExport::mk(Refl(), Refl()),
            Library::NamedExport::mk(Refl(), Refl()),
            Library::NamedExport::mk(Refl(), Refl()))
    }}"""
