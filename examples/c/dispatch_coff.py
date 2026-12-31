"""Match real AMD64 COFF relocations to the measured PE image."""

from check import bytes_term
from coff_ranges import HEADER, SECTION, RELOC, WORD, symbols
from dispatch_source import MAIN, WRITE
from k1 import require
from object_tables import directory, single


def extract(data, image):
    """Propose section placement, then check every affected field in both functions."""
    _, n, _, table, count, _, _ = HEADER.unpack_from(data)
    sections = {}
    for i in range(n):
        name, _, _, size, start, rel, _, records, _, _ = SECTION.unpack_from(data, 20 + i * 40)
        label = name.rstrip(b"\0")
        if label in (b".text", b".rdata"):
            require(label not in sections, "ambiguous section")
            sections[label] = i + 1, start, size, rel, records
    text = sections[b".text"]
    readonly = sections[b".rdata"]
    labels = list(symbols(data, table, count))

    def symbol(name, where):
        return single((idx, start) for idx, key, start, section, _, _ in labels
                      if key == name and section == where[0])

    main_id, begin = symbol(MAIN.encode(), text)
    _, caller = symbol(WRITE.encode(), text)
    code_id, _ = symbol(b".text", text)
    data_id, _ = symbol(b".rdata", readonly)
    address = image["main"]["pc"]
    base = address - begin
    require(image["caller"]["pc"] == base + caller, "different text contributions")
    arrays = [w for w in image["windows"] if not w.get("bitset")]
    first = arrays[0]
    inline = WORD.unpack_from(data, text[1] + begin + first["offset"] + 3)[0]
    constants = address + first["table"] - inline
    prefix = RELOC.unpack_from(data, readonly[3])[0]
    placement = (base, constants, begin, caller, code_id, data_id, main_id, prefix)
    refs = {code_id: base, data_id: constants, main_id: address}
    changes = []
    for name, start in (("main", begin), ("caller", caller)):
        code = bytes.fromhex(image[name]["code"])
        body = bytearray(data[text[1]+start:text[1]+start+len(code)])
        for i in range(text[4]):
            at, sym, kind = RELOC.unpack_from(data, text[3] + 10*i)
            require(kind == 4 and at + 4 <= text[2], "expected a four-byte text field")
            if at + 4 <= start or start + len(code) <= at:
                continue
            require(start <= at and at + 4 <= start + len(code) and sym in refs, "unresolved text patch")
            pos = at - start
            value = int.from_bytes(body[pos:pos+4], "little", signed=True)
            fixed = refs[sym] + value - (base + at + 4)
            body[pos:pos+4] = fixed.to_bytes(4, "little", signed=True)
            changes.append(dict(function=name, offset=pos, symbol=sym, addend=value, displacement=fixed))
        require(body == code, "text differs after REL32")
    ordered = sorted(arrays, key=lambda w: w["table"])
    index = 0
    for w in ordered:
        require(constants + prefix + 4*index == address + w["table"], "hole between tables")
        for value in w["slots"]:
            at, sym, kind = RELOC.unpack_from(data, readonly[3] + 10*index)
            require((at, sym, kind) == (prefix + 4*index, code_id, 4), "unexpected table relocation")
            old = WORD.unpack_from(data, readonly[1] + at)[0]
            require(base + old == constants + at + 4 + value, "incorrect table displacement")
            index += 1
    require(index == readonly[4], "unused data relocations")
    return dict(data=readonly, placement=placement, text=changes, rows=index)


def values(numbers):
    return ", ".join(map(str, numbers))


def checked_run(i, w, data, details):
    target = f"Array{i}::table"
    theorem = f"    theorem entries{i}: Rel32::table(object, data, place, {target}) = Some(true)"
    if w["count"] <= 144:
        return theorem + " { Refl() }"
    text, virtual, main = details["placement"][:3]
    start = details["data"][1] + (text + main + w["table"] - virtual)
    raw = [WORD.unpack_from(data, start + 4*j)[0] for j in range(w["count"])]
    chunks = []
    offset = text + main + w["table"]
    mid = len(raw) // 2
    for a, b, label in ((0, mid, "Left"), (mid, len(raw), "Right")):
        nums = values(v % 2**32 for v in w["slots"][a:b])
        parts = ", ".join(f"({v}, ())" for v in raw[a:b])
        key = label + str(i)
        chunks.append(f"""    fn words{key} → List<u32> {{ [{nums}] }}

    fn raw{key} → List<Bytes::Row([4])> {{ [{parts}] }}

    theorem part{key}: Rel32::inline(place.text, words{key}, {offset+4*a}, raw{key}) = true {{ Refl() }}""")
    chunks.append(f"""    theorem found{i}: Rel32::addends(object, data, place, {target})
        = Some(rawLeft{i} ++ rawRight{i})
    {{ Refl() }}

    theorem match{i}: Rel32::inline(place.text, {target}.words,
        place.text + place.main + {target}.table, rawLeft{i} ++ rawRight{i}) = true
    {{
        Rel32::append(place.text, wordsLeft{i}, wordsRight{i}, rawLeft{i}, rawRight{i}, {offset},
            partLeft{i}, partRight{i})
    }}

{theorem} {{
        rw(Rel32::table, found{i}, Option::bind_ret_l, match{i});
        Refl()
    }}""")
    return "\n\n".join(chunks)


def checks(label, image, data, details):
    p = details["placement"]
    rows = []
    terms = []
    for i, w in enumerate(image["windows"]):
        if w.get("bitset"):
            terms.append("()")
            continue
        rows.append(checked_run(i, w, data, details))
        terms.append(f"entries{i}")
    tables = "".join(f"({name}, " for name in terms) + "()" + ")" * len(terms)
    cells = "\n\n".join(rows)
    return f"""namespace Input {{
{bytes_term("object", data)}

    fn abi → Target {{ Target::windows }}

{directory("windows", data)}

    fn data → Rel32::Data {{ Rel32::Data::mk({values(details["data"])}) }}

    fn place → Rel32::Placement {{ Rel32::Placement::mk({values(p)}) }}

    theorem constants: Rel32::read_data(object, tables, data.index) = Some(data) {{ Refl() }}

    theorem refs: Rel32::labels(object, reference.id, tables, data, place) = Some(true) {{ Refl() }}

    theorem main: tables.find(abi, object, reference.id, generalBody.bytes.len()) = Some(place.main) {{ Refl() }}

    theorem writer: tables.find(abi, object, Source::Dispatch::Cases::caller.id, writeBody.bytes.len())
        = Some(place.writer)
    {{ Refl() }}

    theorem first: Rel32::patched(object, tables, place, place.main, generalBody.bytes.len())
        = Some(generalBody.bytes)
    {{ Refl() }}

    theorem second: Rel32::patched(object, tables, place, place.writer, writeBody.bytes.len())
        = Some(writeBody.bytes)
    {{ Refl() }}

    theorem relocations: Rel32::table_relocations(object, data, place) = Some(true) {{ Refl() }}

{cells}

    theorem linked: Rel32::Link(object, Source::Dispatch::Cases::program, pair) {{
        Rel32::Link::mk(tables, data, place, index, constants, refs, main, writer, ⟨Refl(), Refl()⟩, Refl(),
            first, second, relocations, {tables})
    }}

    theorem checked: Rel32::Checked(object, Source::Dispatch::{label}::file, Source::Dispatch::Cases::program, pair) {{
        Rel32::Checked::mk(linked, accepted)
    }}
}}"""
