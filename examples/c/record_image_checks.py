"""Change the library directory without touching its instructions."""

from pathlib import Path
import struct

from directory_proof import Elf
from field_checks import refuses
from k1 import require
from object_tables import single
from pe_exports import read_image
from record_elf import Symbols, term


def linux(data, caller):
    elf = Elf.inspect(data)
    start = elf.header[5]
    j = single(i for i in range(elf.header[10])
               if struct.unpack_from("<II", data, start + 56 * i) == (1, 5))
    yield "machine", 18, "Elf::Raw::parse_header(@) = Some(hdr)"
    yield "load", start + 56*j + 4, "Elf::Raw::parse_phdrs(@, hdr) = Some(segments)"
    yield "attributes", elf.header[6] + elf.tables[0] * 64 + 8, "Elf::Raw::parse_shdrs(@, hdr) = Some(sections)"
    for tag, kind, offset in [("regular", 2, 16), ("dynamic", 11, 8)]:
        syms = Symbols.inspect(elf, tag, kind)
        i = single(i for i, s in enumerate(syms.rows)
                   if syms.names.startswith(caller.encode("ascii") + b"\0", s[0]))
        yield tag, syms.table[4] + i * 24 + offset, f"Elf::Raw::parse_symtab(@, {tag}) = Some({tag}_rows)"
        if kind == 11:
            row = syms.rows[i]
            yield "spelling", syms.pool[4] + row[0], (
                f'Resolve::symbol(@, elf, dynamic, dynamic_rows, outer.name) = Some({term("Sym", row)})')


def windows(data, names):
    _, _, _, ordinals = read_image(data, list(names))
    pe, = struct.unpack_from("<I", data, 60)
    opt = pe + 24
    rva, = struct.unpack_from("<I", data, opt + 112)
    base, _, raw = struct.unpack_from("<III", data, opt + 240 + 40 + 12)
    eat, pointers = struct.unpack_from("<II", data, raw + rva - base + 28)
    first, = struct.unpack_from("<I", data, raw + pointers - base)
    yield "machine", pe + 4, "Dll::Headers(@, layout)"
    yield "import", opt + 120, "Dll::Directories(@, layout, image)"
    yield "attributes", opt + 240 + 39, (
        "Dll::Section::read(@, layout.table(), Coff::text_label, Dll::executable) = Some(image.text)")
    for key, pos in [("address", raw + eat - base), ("spelling", raw + first - base), ("ordinal", ordinals)]:
        yield key, pos, "image.exports(@) = Some(rows)"


def body(expr):
    if expr.startswith("Dll::Headers("):
        return "Dll::Headers::mk(" + ", ".join(["Refl()"] * 10) + ")"
    if expr.startswith("Dll::Directories("):
        return "Dll::Directories::mk(" + ", ".join(["Refl()"] * 7) + ")"
    return "Refl()"


def group(i, library, caller):
    ns = library["directory"].removesuffix("::intact")
    data = Path(library["image"]).read_bytes()
    tests = linux(data, caller) if library["model"] == "lp64" else windows(data, library["exports"])
    tests = list(tests)
    at = library["offset"]
    require(all(not (at <= pos < at + len(bytes.fromhex(library["text"]))) for _, pos, _ in tests),
            "changed machine code")
    return claims(ns, i, data, tests)


def claims(ns, i, data, tests):
    lines, names = [f"namespace {ns} {{"], []
    for key, pos, expr in tests:
        name = f"altered_{key}_{i}"
        names.append(name)
        file = f"wrong_{key}_{i}"
        lines.append(f"""    fn {file} → List<u8> {{
        object.take({pos}) ++ [{data[pos] ^ 1}, ..object.drop({pos + 1})]
    }}
    theorem original_{key}_{i}: {expr.replace("@", "object")} {{ {body(expr)} }}
    theorem {name}: {expr.replace("@", file)} {{ {body(expr)} }}""")
    lines.append("}")
    return lines, names


def rejected(out, report):
    header = """import self::images;
import examples::c::directory::shared;
import examples::c::directory::section;
import native::elf::parse;
import std::core::option;
import std::data::list::list;
import std::data::list::window;
import std::word;"""
    seen, groups = set(), []
    for i, im in enumerate(report["libraries"]):
        if im["directory"] not in seen:
            groups.append(group(i, im, report["function"]))
            seen.add(im["directory"])
    total = run(out, "directory", groups, header)
    print(f"  rejected {total} library mutations with unchanged instructions")
    return total


def run(out, kind, groups, header):
    total = 0
    for start in range(0, len(groups), 8):
        code, goals = [[x for xs in col for x in xs] for col in zip(*groups[start:start + 8])]
        actual = refuses(out / f"bad_{kind}{start}.hthr", "\n\n".join([header] + code) + "\n", goals)
        require(all("proves an equality only when both sides compute to the same value" in msg for msg in actual), actual)
        total += len(goals)
    return total
