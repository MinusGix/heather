"""Propose PE offsets and expanded C intervals for the function identity experiment.

The Heather reader works from the complete DLL, with separate checks for
the export name, ordinal and address tables. The host's offsets are hints.
"""

from dataclasses import dataclass
import struct

from check import bytes_term
from clang_cl import EXPORTS, MODES, SEARCHES
from coff_ranges import packaged
from compare import subject
from k1 import require
from object_tables import packaged as contribution
from read import sha256, source_text
import search_paths
from validate import SOURCE


@dataclass(frozen=True)
class Region:
    rva: int
    size: int
    offset: int
    raw: int

    def term(self):
        return f"Section::mk({self.rva}, {self.size}, {self.offset}, {self.raw})"


def read_image(data, expected=EXPORTS):
    def get(fmt, offset):
        return struct.unpack_from("<" + fmt, data, offset)

    pe, = get("I", 0x3c)
    opt = pe + 24
    directory, size = get("II", opt + 112)

    def section(i):
        length, rva, raw, off = get("IIII", opt + 240 + 40 * i + 8)
        return Region(rva, length, off, raw)

    text, ro = section(0), section(1)

    def pos(rva):
        return rva - ro.rva + ro.offset

    n, m, eat, names, ords = get("IIIII", pos(directory) + 20)
    require(n == m == len(expected), f"expected {len(expected)} named exports")
    entries = {}
    for j in range(m):
        ptr, = get("I", pos(names) + 4 * j)
        name = data[pos(ptr):data.index(0, pos(ptr))].decode("ascii")
        i, = get("H", pos(ords) + 2 * j)
        require(i < n, "ordinal outside the export table")
        addr, = get("I", pos(eat) + 4 * i)
        entries[name] = addr
    require(list(entries) == sorted(expected) and len(entries) == n, entries)
    header = f"Image::mk({text.term()}, {ro.term()}, {directory}, {size})"
    return header, entries, text, pos(ords)


def evidence(data):
    im, a, _, _ = read_image(data)
    addresses = ", ".join(hex(a[k]) for k in sorted(EXPORTS))
    return "\n\n".join([bytes_term("file", data, element="u8"), f"""    fn image → Image {{ {im} }}

    fn rvas → Addresses {{ Addresses::mk({addresses}) }}

    theorem layout: read(file) = Some(image) {{ Refl() }}

    theorem names: image.exports(file) = Some(rvas.named()) {{ Refl() }}

    theorem directory: Directory(file, image, rvas) {{ Directory::mk(layout, names) }}"""])


def inputs(out, report, tag):
    unit = report["units"][tag]
    data = (out / (tag + ".i")).read_bytes()
    require(sha256(data) == unit["input_sha256"], f"changed {tag}.i")
    texts = []
    prev = 0
    for d in unit["declarations"]:
        a, b = d["span"]
        text = data[a:b]
        require(prev <= a < b <= len(data) and sha256(text) == d["sha256"]
                and text == d["text"].encode("ascii"), f"changed declaration in {tag}.i")
        texts.append(text)
        prev = b
    return texts


def comparison(out, report, *, alias=False):
    call = inputs(out, report, "call")
    equal = inputs(out, report, "equal")
    require(call[:4] == equal[:4] and len(call) == 6 and len(equal) == 5, "expected the shared header")
    if alias:
        call[5] = call[5].replace(b"find_in_lanes", b"find_byte")
    keys = ["signature", "one", "other", "comparison", "direct", "separate", "equal"]
    rows = [source_text(k, v) for k, v in zip(keys, [*call, equal[4]], strict=True)]
    args = ", ".join("Expanded::" + k for k in keys)
    return "\n\n".join([*rows, f"""    fn source → Source::Identity::Program {{ Source::Identity::Program::mk({args}) }}

    theorem answers: Source::Identity::answers(source, b"find_byte", b"find_in_lanes")
        = Some((false, false)) {{ Refl() }}"""])


IMPORTS = """import examples::c::identity::search;
import std::data::list::list;
import std::word;
""" + search_paths.IMPORTS


def searches(out, report):
    path = out / "pair.obj"
    data = path.read_bytes()
    unit = report["units"]["pair"]
    require(sha256(data) == unit["object_sha256"], "changed COFF object")
    sections = [packaged(data, name) for name in SEARCHES]
    require(all(sections) and sections[0].section != sections[1].section, "expected two distinct contributions")
    code = search_paths.disassemble(path, 0, sections[0].length, symbol=SEARCHES[0])
    blocks = ["namespace C::Object::Walk::PairDll {", search_paths.shape("windows", code),
              bytes_term("object", data)]
    for name, part in zip(SEARCHES, sections, strict=True):
        terms, info = subject(out / name, "input", "function")
        require(info["function"] == name and info["input_sha256"] == unit["input_sha256"]
                and info["model"] == "llp64", info)
        blocks.extend([f"namespace {name} {{", *terms, SOURCE, contribution(name, part, "code.bytes()"),
                       search_paths.conclude("loop", "paths", packaged=True), "}"])
    blocks.append("}")
    return "\n\n".join(blocks)


def block(label, rva, code):
    return f"""    theorem {label}: Block(file, image, {rva}, {code}) {{
        Block::mk(Refl(), Code::decoded({code}, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))
    }}"""


def export(name, field):
    scope = "Object::Walk::PairDll"
    return f"""    theorem {name}: Object::Walk::Exported(file, image, rvas.{field}, b"{name}",
        {scope}::{name}::input, {scope}::object, {scope}::loop)
    {{
        Object::Walk::Exported::mk({scope}::{name}::accepted, Refl(), Refl(), Refl())
    }}"""


def trial(data, mode):
    _, a, text, _ = read_image(data)
    pc = text.offset + a["separate"] - text.rva
    first, second = (struct.unpack_from("<i", data, pc + i)[0] % (1 << 64) for i in (3, 10))
    folded = "true" if mode == "icf" else "false"
    return "\n\n".join([
        f"    fn deltas → Deltas {{ Deltas::mk({hex(first)}, {hex(second)}) }}",
        block("immediate", "rvas.direct", "direct"),
        block("through", "rvas.separate", "separate(deltas)"),
        block("compare_body", "rvas.separate + 32", "helper"),
        "    theorem resolved: Resolved(rvas, deltas) { Resolved::mk(Refl(), Refl()) }",
        f"""    theorem comparisons: Trial(source, file, image, rvas, deltas, {folded}) {{
        Trial::mk(answers, directory, immediate, through, compare_body, resolved, Refl())
    }}""",
        export("find_byte", "one"), export("find_in_lanes", "other")])


def module(out, report):
    blocks = [IMPORTS, searches(out, report), "namespace C::Dll::Windows {", comparison(out, report)]
    for mode in MODES:
        info = report["images"][mode]
        data = (out / mode / "search.dll").read_bytes()
        require(sha256(data) == info["sha256"], f"changed {mode} DLL")
        _, addresses, _, _ = read_image(data)
        if "offsets" in info:
            require(info["offsets"] == addresses, "runtime addresses disagree with the export table")
        if mode == "safeicf":
            require(data == (out / "noicf" / "search.dll").read_bytes(), "expected the same DLL bytes")
            continue
        blocks.extend([f"namespace {mode} {{", evidence(data), trial(data, mode), "}"])
    blocks.append("}\n")
    return "\n\n".join(blocks)
