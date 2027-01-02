"""Generate a reusable checked program from instruction bytes and an object."""

from check import bytes_term, literal
from k1 import require
import object_tables
import relocate_code
from read import sha256


IMPORTS = """// Checked extraction and decoding. Function behavior is a separate theorem.
import examples::c::object::targets;
import std::core::option;
import std::data::list::list;
import std::data::list::mem;
import std::data::list::window;
import x86::Thread::Fetch;
import x86::Thread::Image;
"""


def imports(rows):
    encoder = "import x86::Thread::Encoded;\n" if any(r["features"] for r in rows) else ""
    mapped = "import examples::c::object::placed;\n" if any("relocation" in r for r in rows) else ""
    staged = ("import examples::c::object::coff_index;\nimport std::data::bytes;\n"
              if any(map(relocate_code.indexed, rows)) else "")
    return IMPORTS + encoder + mapped + staged


def groups(rows):
    block = []
    for row in rows:
        if block and (len(block) == 5 or bool(block[0]["features"]) != bool(row["features"])):
            yield block
            block = []
        block.append(row)
    if block:
        yield block


def decode(rows, *, expose_bytes=False, propose=None, decode_block=False):
    """Check small groups separately and join their universal decoder proofs."""
    def instruction(row):
        raw = literal(bytes.fromhex(row["bytes"]))
        if propose is not None:
            # The same Code::RightWith proof checks each proposed term
            # on every supported CPU. Keep the decoder out of path proofs.
            return f"AsmLine::mk({raw}, {propose(row)})"
        line = f"candidate(features, {raw}).get(Triv)"
        # Code.from skips instructions by their size. Expose the bytes of
        # skipped instructions without normalizing the decoder on each jump.
        return f"AsmLine::mk({raw}, {line}.instr)" if expose_bytes else line

    text, parts = [], []
    for block in groups(rows):
        name = "block" + str(block[0]["offset"])
        lines = "\n".join(f"        {instruction(r)}," for r in block)
        if decode_block:
            require(propose is not None, "the block tactic expects explicit instructions")
            proof = "by c_decode_block"
        elif block[0]["features"]:
            proof = f"Code::encoded(features, {name}, Refl())"
        else:
            proof = f"Code::right_with(features, {name}, Code::decoded({name}, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))"
        text.append(f"""    fn {name} → Code {{
        [
{lines}
        ]
    }}

    theorem {name}_right: Code::RightWith(features, {name}) {{
        {proof}
    }}""")
        parts.append((name, name + "_right"))
    # Keep both the concatenation and its proof shallow.
    while len(parts) > 1:
        pairs = []
        for i in range(0, len(parts) - 1, 2):
            (a, first), (b, last) = parts[i:i + 2]
            pairs.append((f"({a} ++ {b})", f"Lift::join(features, {a}, {b}, {first}, {last})"))
        if len(parts) % 2:
            pairs.append(parts[-1])
        parts = pairs
    (code, right), = parts
    text.append(f"""    fn lines → Code {{ {code} }}

    theorem decoded: Code::RightWith(features, lines) {{ {right} }}""")
    return "\n\n".join(text)


def location(row, directory):
    start, skip, pos = row["start"], row["skip"], row["offset"]
    if row["extent"] == "NODUPLICATES contribution":
        return f"""    fn site → Site {{ Site::packaged({row["section"]}) }}

    theorem found: site.found(abi, object, name, {pos}, bytes.len()) {{ ⟨Refl(), Refl()⟩ }}"""
    search, proof = directory.position(row) if directory else ("", " Refl() ")
    clear = directory.clear() if directory else "Refl()"
    binding = "Binding::" + row["binding"]
    exact = str(row["extent"] == "ELF symbol").lower()
    return f"""    fn site → Site {{ Site::text({binding}, {start}, {skip}, {exact}) }}

{search}    theorem position: tables.interval(abi, object, name, {binding}, {start}, {start + skip},
        bytes.len(), {exact}) = Some(true) {{{proof}}}

    theorem untouched: tables.clear(abi, object, {start + skip}, bytes.len()) = Some(true) {{ {clear} }}

    theorem found: site.found(abi, object, name, {pos}, bytes.len()) {{
        Span::mk(tables, index, named, position, untouched, Refl())
    }}"""


def certificate(row, label, *, expose_bytes=False, propose=None, decode_block=False, directory=None):
    pos = row["offset"]
    body = b"".join(bytes.fromhex(item["bytes"]) for item in row["lines"])
    require(sha256(body) == row["bytes_sha256"], "different instruction bytes")
    if "relocation" in row:
        require(row["linked"]["bytes"] == body.hex(), "different linked instructions")
        extraction = relocate_code.rebuild(row)
        program = relocate_code.PROGRAM
    else:
        extraction = location(row, directory) + f"""

    theorem contents: object.slice({pos}, bytes.len()) = Some(bytes) {{ Refl() }}"""
        program = f"""    theorem checked: Checked(abi, object, name, site, {pos}, features, lines) {{
        Checked::mk({{ rw(assembled); found }}, {{ rw(assembled); contents }}, decoded)
    }}

    theorem program(
        own: Rights, base: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own),
        held: own.Holds(base, object.drop({pos}).take(bytes.len())),
    ): Program(own, base, lines) {{
        checked.program(sound, cpu, {{ rw(assembled); held }})
    }}"""
    proof = f"""namespace {label} {{
    fn name → List<Byte> {{ b"{row["name"]}" }}

{bytes_term("bytes", body)}

{extraction}

    fn features → List<Feature> {{ [{", ".join("Feature::" + f for f in row["features"])}] }}

{decode(row["lines"], expose_bytes=expose_bytes, propose=propose, decode_block=decode_block)}

    theorem assembled: lines.bytes() = bytes {{ Refl() }}

{program}

    theorem destinations: targets(lines, 0) = {row["targets"]} {{ Refl() }}

    theorem branches: internal(lines) = {str(row["internal"]).lower()} {{ rw(internal, destinations); Refl() }}"""
    if "linked" in row and "relocation" not in row:
        linked = bytes.fromhex(row["linked"]["bytes"])
        proof += f"""

{bytes_term("image", linked)}

    theorem same: bytes = image {{ Refl() }}

    theorem loaded(
        own: Rights, base: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own),
        held: own.Holds(base, image),
    ): Program(own, base, lines) {{
        checked.program(sound, cpu, {{ rw(-checked.contents.right, assembled, same); held }})
    }}"""
    return proof + "\n}"


def symbol(row):
    return "Fn_" + row["name"].replace("_", "__").replace(".", "_dot_")


def unit(label, data, rows, *, expose_bytes=False, propose=None, decode_block=False, directory=None):
    target = rows[0]["target"]
    require(all(r["target"] == target and r["object_sha256"] == sha256(data) for r in rows), "mixed objects")
    require(directory is None or directory.data == data, "directory from a different object")
    terms = [f"namespace C::Object::Lift::{label} {{", f'    fn abi → Target {{ Target::{rows[0]["abi"]} }}',
             directory.file() if directory else bytes_term("object", data)]
    if any("relocation" in r for r in rows):
        require(all("relocation" in r for r in rows), "mixed link modes")
        terms.extend(relocate_code.sections(rows, data))
        terms.append(relocate_code.values(rows))
    elif any(r["extent"] != "NODUPLICATES contribution" for r in rows):
        terms.append(directory.declarations() + directory.patches() if directory else object_tables.directory(target, data))
    for row in rows:
        terms.append(certificate(row, symbol(row), expose_bytes=expose_bytes, propose=propose,
                                 decode_block=decode_block, directory=directory))
    terms.append("}")
    return "\n\n".join(terms)
