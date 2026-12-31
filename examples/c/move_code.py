"""Bind a reverse loop to the original ELF or COFF archive member."""

from pathlib import Path
import struct

from check import bytes_term
from field_checks import refuses
from k1 import require
import object_tables
from read import invoke, sha256


# A hint for a proposal, not the instruction stream to prove. Heather
# independently checks the table offsets, extent, every byte and decode.
SHAPES = {
    ("linux", "gcc"): ("single", 23, "0fb608"),
    ("mingw", "gcc"): ("single", 23, "0fb608"),
    ("linux", "clang"): ("pair", 35, "0fb60c32"),
    ("mingw", "clang"): ("pair", 41, "420fb60c07"),
}


def member(row):
    original = row["versions"]["loop"]
    path = Path(original["object"])
    data = path.read_bytes()
    require(sha256(data) == original["object_sha256"] and
            invoke(["ar", "p", row["archive"], path.name]) == data, "different archive member")
    return data


def offsets(profile, data):
    return object_tables.elf(data) if profile == "linux" else object_tables.coff(data)


def locate(row):
    data = member(row)
    original = row["versions"]["loop"]
    name = row["profile"]
    shape, size, load = SHAPES[name, row["driver"]]
    _, _, pos, n, *_, changes = offsets(name, data)
    code = data[pos:pos + n]
    require(sha256(code) == original["text_sha256"], "different text section")
    symbols = invoke(["nm", "-P", "--defined-only", original["object"]]).splitlines()
    (start,) = [int(line.split()[2], 16) for line in symbols if line.startswith(b"inet_pton6 t ")]
    jump = bytes([0x75, 256 - size])
    (at,) = [i for i in range(start, n - size + 1)
             if code.startswith(bytes.fromhex(load), i) and code.startswith(jump, i + size - 2)]
    return dict(shape=shape, target="sysv" if name == "linux" else "windows", symbol="inet_pton6",
                start=start, at=at, file_offset=pos + at, length=size, bytes=code[at:at + size].hex(),
                text_relocations=changes)


def window(row, data):
    case = row["window"]
    start, at = case["start"], case["at"]
    return f"""    fn abi → Object::Target {{ Object::Target::{case["target"]} }}

    fn body → Object::Shift::Body {{ Object::Shift::Body::{case["shape"]} }}

{bytes_term("object", data)}

{object_tables.directory(row["profile"], data)}

    fn code → List<Byte> {{ body.code(abi).bytes() }}

    theorem location: tables.inside(abi, object, b"inet_pton6", {start}, {at}, code.len()) = Some(true) {{
        Refl()
    }}

    theorem relocations: tables.clear(abi, object, {at}, code.len()) = Some(true) {{ Refl() }}

    theorem contents: object.slice(tables.text + {at}, code.len()) = Some(code) {{ Refl() }}

    theorem interval: Object::Inside(abi, object, b"inet_pton6", code) {{
        Object::Inside::mk(tables, {start}, {at}, index, named, location, relocations, contents)
    }}"""


def theorem(row):
    require(locate(row) == {k: v for k, v in row["window"].items() if k != "theorem"}, "changed symbol or loop")
    return window(row, member(row)) + """

    theorem certified: Object::Shift::Certificate(body, abi, object, group) {
        Object::Shift::Certificate::mk(interval, checked)
    }

    theorem run(
        own: Rights, v: View, sound: Rights::Sound(own),
        loaded: certified.Loaded(own, v.rip),
        data: Object::Shift::Input(own, body, abi, v),
    ): Eventually(own, Object::Shift::Refines(own, body, abi, v, data, group), v) {
        certified.implements(own, v, sound, loaded, data)
    }"""


def negative(out, rows, imports):
    """Mutate one field per complete original. A failure must be at the intended check."""
    tested = []
    for row in rows:
        data = member(row)
        case = row["window"]
        start, at = case["start"], case["at"]
        pos, size = case["file_offset"], case["length"]
        *_, rel, count = offsets(row["profile"], data)
        require(count and data[pos + size - 2] == 0x75, "need a relocation and the loop branch")
        # Change the register selected by ModRM, byte to clear, or back edge.
        load = bytes.fromhex(SHAPES[row["profile"], row["driver"]][2])
        modrm = pos + load.index(0xb6) + 1
        clear = pos + data[pos:pos + size].index(b"\xc6")
        value = clear + 3
        require(data[value] == 0, "expected a zero immediate")
        for label, index in [("register", modrm), ("value", value), ("branch", pos + size - 1),
                             ("relocation", rel), ("symbol", None)]:
            changed = bytearray(data)
            expected = "contents"
            if label == "relocation":
                struct.pack_into("<Q" if row["profile"] == "linux" else "<I", changed, index, at - 1)
                expected = "relocations"
            elif label == "symbol":
                expected = "location"
            else:
                changed[index] ^= 1
            text = window(row, bytes(changed))
            if label == "symbol":
                # Use the false claim consistently in the location check and
                # its consumer. Only the comparison with the file should fail.
                wrong = window({**row, "window": {**case, "start": start + 1}}, data)
                require(text != wrong, "symbol control did not change the start")
                text = wrong
            key = row["driver"] + "_" + label
            test = imports + "\nnamespace C::Store::Shift::Control {\n" + text + "\n}\n"
            refuses(out / (key + ".hthr"), test, expected)
            tested.append(key)
    print("Rejected", len(tested), "object changes and incorrect symbol claims", flush=True)
    return tested
