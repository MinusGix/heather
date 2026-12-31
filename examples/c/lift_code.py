"""Generate a reusable checked program from instruction bytes and an object."""

from check import bytes_term, literal
from k1 import require
import object_tables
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
    return IMPORTS + encoder


def groups(rows):
    block = []
    for row in rows:
        if block and (len(block) == 5 or bool(block[0]["features"]) != bool(row["features"])):
            yield block
            block = []
        block.append(row)
    if block:
        yield block


def decode(rows):
    """Check small groups separately and join their universal decoder proofs."""
    text, parts = [], []
    for block in groups(rows):
        name = "block" + str(block[0]["offset"])
        lines = "\n".join(f'        candidate(features, {literal(bytes.fromhex(r["bytes"]))}).get(Triv),'
                          for r in block)
        if block[0]["features"]:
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


def location(row):
    start, skip, pos = row["start"], row["skip"], row["offset"]
    if row["extent"] == "NODUPLICATES contribution":
        return f"""    fn site → Site {{ Site::packaged({row["section"]}) }}

    theorem found: site.found(abi, object, name, {pos}, bytes.len()) {{ ⟨Refl(), Refl()⟩ }}"""
    binding = "Binding::" + row["binding"]
    exact = str(row["extent"] == "ELF symbol").lower()
    return f"""    fn site → Site {{ Site::text({binding}, {start}, {skip}, {exact}) }}

    theorem position: tables.interval(abi, object, name, {binding}, {start}, {start + skip},
        bytes.len(), {exact}) = Some(true) {{ Refl() }}

    theorem untouched: tables.clear(abi, object, {start + skip}, bytes.len()) = Some(true) {{ Refl() }}

    theorem found: site.found(abi, object, name, {pos}, bytes.len()) {{
        Span::mk(tables, index, named, position, untouched, Refl())
    }}"""


def certificate(row, label):
    pos = row["offset"]
    body = b"".join(bytes.fromhex(item["bytes"]) for item in row["lines"])
    require(sha256(body) == row["bytes_sha256"], "different instruction bytes")
    proof = f"""namespace {label} {{
    fn name → List<Byte> {{ b"{row["name"]}" }}

{bytes_term("bytes", body)}

{location(row)}

    theorem contents: object.slice({pos}, bytes.len()) = Some(bytes) {{ Refl() }}

    fn features → List<Feature> {{ [{", ".join("Feature::" + f for f in row["features"])}] }}

{decode(row["lines"])}

    theorem assembled: lines.bytes() = bytes {{ Refl() }}

    theorem checked: Checked(abi, object, name, site, {pos}, features, lines) {{
        Checked::mk({{ rw(assembled); found }}, {{ rw(assembled); contents }}, decoded)
    }}

    theorem program(
        own: Rights, base: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own),
        held: own.Holds(base, object.drop({pos}).take(bytes.len())),
    ): Program(own, base, lines) {{
        checked.program(sound, cpu, {{ rw(assembled); held }})
    }}

    theorem destinations: targets(lines, 0) = {row["targets"]} {{ Refl() }}

    theorem branches: internal(lines) = {str(row["internal"]).lower()} {{ rw(internal, destinations); Refl() }}"""
    if "linked" in row:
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


def unit(label, data, rows):
    target = rows[0]["target"]
    require(all(r["target"] == target and r["object_sha256"] == sha256(data) for r in rows), "mixed objects")
    terms = [f"namespace C::Object::Lift::{label} {{", f'    fn abi → Target {{ Target::{rows[0]["abi"]} }}',
             bytes_term("object", data)]
    if any(r["extent"] != "NODUPLICATES contribution" for r in rows):
        terms.append(object_tables.directory(target, data))
    for row in rows:
        terms.append(certificate(row, symbol(row)))
    terms.append("}")
    return "\n\n".join(terms)
