"""Bind a reverse loop to the original ELF or COFF archive member."""

from pathlib import Path
import struct

from check import bytes_term
from field_checks import refuses
from k1 import require
import move_links
import move_region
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
    target = "sysv" if name == "linux" else "windows"
    return dict(shape=shape, target=target, symbol="inet_pton6", region=move_region.locate(shape, target, at, size),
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
    proposed = {k: v for k, v in row["window"].items() if k not in ("theorem", "guarded")}
    require(locate(row) == proposed, "changed symbol or block")
    data = member(row)
    code = window(row, data) + """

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
    linked = move_links.proofs(row, data, *move_region.interface(proposed))
    return "\n\n".join([code, move_region.proof(proposed), linked])


def changes(row, data, rel):
    """Damage the guarded paths while leaving the scalar body intact."""
    case = row["window"]
    group = case["region"]
    offsets = group["offsets"]
    first = case["file_offset"] - case["at"] + group["at"]
    before = data[first:case["file_offset"]]
    if case["shape"] == "single":
        head = "before"
        guard = before.index(b"\x85\xc9\x7e") + 3
    else:
        head = "check"
        guard = offsets["choose"] - 4
        require(before[guard - 2:guard] == b"\x0f\x8e", "expected the zero-count branch")
        # Forward jump past the intervening IPv4 code to the word path.
        opcode = before.index(b"\xe9", offsets["cutoff"], offsets["wide"])
        require(opcode + 5 + int.from_bytes(before[opcode + 1:opcode + 5], "little") == offsets["wide"],
                "expected the forward jump")
        word = offsets["transfer"] + 13
        require(before[word - 3] == 0xc7 and before[word:word + 4] == bytes(4), "expected a word clear")
        for key, name, offset in [("forward", "cutoff", opcode + 1), ("word", "transfer", word)]:
            changed = bytearray(data)
            changed[first + offset] ^= 1
            yield key, name, bytes(changed)
    changed = bytearray(data)
    changed[first + guard] ^= 1
    yield "guard", head, bytes(changed)
    changed = bytearray(data)
    struct.pack_into("<Q" if row["profile"] == "linux" else "<I", changed, rel, group["at"] - 1)
    yield "straddle", head, bytes(changed)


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
        for label, name, changed in changes(row, data, rel):
            key = row["driver"] + "_" + label
            selected = [window(row, changed), move_region.region(case), move_region.piece(case, name)]
            test = imports + "\nnamespace C::Store::Shift::Control {\n" + "\n\n".join(selected) + "\n}\n"
            refuses(out / (key + ".hthr"), test, "part_" + name)
            tested.append(key)
        for item in row["links"]:
            # Recompute even the claimed difference list. A change outside
            # the patches must still fail the relocation check in Heather.
            caller = item["caller"]
            linked = bytearray.fromhex(item["bytes"])
            offset = 0 if caller == "gcc" else len(linked) - 1
            linked[offset] ^= 1
            position = case["region"]["at"] + offset
            require(position not in item["edits"], "expected an unchanged instruction")
            absent = f"""    theorem absent: Object::Patch::covered(abi, object, tables, {position}) = Some(false) {{
        Refl()
    }}"""
            key = row["driver"] + "_linked_" + caller
            selected = [window(row, data), move_region.region(case), absent, bytes_term("raw", move_links.original(case, data)),
                        move_links.comparison(case, data, caller, linked)]
            test = imports + "\nnamespace C::Store::Shift::Control {\n" + "\n\n".join(selected) + "\n}\n"
            refuses(out / (key + ".hthr"), test, "patches_" + caller)
            tested.append(key)
    print("Rejected", len(tested), "changes to objects, symbol claims and linked code", flush=True)
    return tested
