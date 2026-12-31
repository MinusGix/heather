"""Propose consecutive sections of one large linked routine and prove their concatenation."""

from check import bytes_term
from k1 import require
import lift_code
import lift_input
import relocate_code


def ranges(row, count=330, limit=1450):
    """Use whole instructions. Don't split near a possible relaxation."""
    rel = row["relocation"]
    base = row["start"] + row["skip"]
    keep = [r["at"] - base for r in rel["fields"] if r["kind"] in (41, 42)]
    lines = row["lines"]
    n = row["length"]
    offsets = [r["offset"] for r in lines] + [n]
    require(offsets[0] == 0, "no first instruction")
    i = 0
    while i < len(lines):
        j = min(i + count, len(lines))
        while j > i and (offsets[j] - offsets[i] > limit or any(
                a - 14 <= offsets[j] < a + 4 for a in keep)):
            j -= 1
        require(i < j, "cannot split before possible relaxation")
        yield offsets[i], offsets[j], lines[i:j]
        i = j


def cut(row, lo, hi, lines):
    base = row["start"] + row["skip"]
    rel = row["relocation"]
    before = rel["before"][2 * lo:2 * hi]
    after = row["linked"]["bytes"][2 * lo:2 * hi]
    fields = [f for f in rel["fields"] if base + lo <= f["at"] < base + hi]
    relaxed = [a for a in rel["relaxed"] if base + lo <= a < base + hi]
    link = dict(row["linked"], bytes=after, address=row["linked"]["address"] + lo)
    changed = dict(rel, before=before, fields=fields, relaxed=relaxed)
    return dict(row, offset=row["offset"] + lo, skip=row["skip"] + lo, length=hi - lo,
                linked=link, relocation=changed, lines=lines, extent="bounded interval")


def section(row, key):
    region = f'Reloc::Region::mk({row["section"]}, label{row["section"]}, Binding::{row["binding"]}, ' \
             f'{row["start"]}, {row["linked"]["text"]})'
    return f"""namespace {key} {{
    fn name → List<Byte> {{ b"{row["name"]}" }}

    fn region → Reloc::Region {{ {region} }}

    fn features → List<Feature> {{ [{", ".join("Feature::" + f for f in row["features"])}] }}
}}"""


def segment(row, key, i):
    payload = b"".join(bytes.fromhex(line["bytes"]) for line in row["lines"])
    require(payload.hex() == row["linked"]["bytes"], "different instruction bytes")
    dests, _ = lift_input.direct(row["lines"], row["linked"]["address"] - row["skip"])
    index = ""
    if row["internal"]:
        index = f"""
    theorem index: Lift::Index(lines, {row["skip"]}, {row["length"]}, {[r["offset"] for r in row["lines"]]}) {{
        Lift::Index::mk({{ rw(assembled); Refl() }}, Refl())
    }}
"""
    return f"""namespace {key}::Part{i} {{
{bytes_term("bytes", payload)}

{relocate_code.rebuild(row)}

{lift_code.decode(row["lines"])}

    theorem assembled: lines.bytes() = bytes {{ Refl() }}

    theorem checked: Reloc::Decoded(abi, object, name, interval, addresses, features, lines) {{
        Reloc::Decoded::mk(matched, assembled, decoded)
    }}

    fn plan → Reloc::Plan {{ Reloc::Plan::one({row["length"]}, relaxed) }}

    fn dests → List<ℕ> {{ {dests} }}

    theorem edges: targets(lines, {row["skip"]}) = dests {{ Refl() }}

    theorem part: Reloc::Parts(abi, object, region, addresses, features, plan, {row["skip"]}, bytes, lines, dests) {{
        Reloc::Parts::single(checked, edges)
    }}
{index}}}"""


def combined(row, key, parts):
    def join(attr, pair=None):
        term = f"Part0::{attr}"
        for i in range(1, parts):
            other = f"Part{i}::{attr}"
            term = f"{pair}({term}, {other})" if pair else f"({term} ++ {other})"
        return term

    i = row["section"]
    exact = relocate_code.truth(row["extent"] == "ELF symbol")
    proof = "rw(internal, destinations); Refl()"
    if row["internal"]:
        proof = f"Lift::Index::all({join('index', 'Lift::Index::join')}, destinations, Refl())"
    elif any(t > row["length"] for t in row["targets"]):
        proof = "Lift::external(destinations, length, Refl())"
    return f"""namespace {key} {{
    fn plan → Reloc::Plan {{ {join("plan", "Reloc::Plan::pair")} }}

    fn lines → Code {{ {join("lines")} }}

    fn bytes → List<Byte> {{ {join("bytes")} }}

    fn dests → List<ℕ> {{ {join("dests")} }}

    theorem position: tables{i}.interval(abi, object, name, region.binding, region.start, region.start, plan.width(), {exact})
        = Some(true) {{ {relocate_code.position(row)} }}

    theorem parts: Reloc::Parts(abi, object, region, addresses, features, plan, 0, bytes, lines, dests) {{
        {join("part", "Reloc::Parts::join")}
    }}

    theorem checked: Reloc::Complete(abi, object, name, region, addresses, features, plan, {exact}, bytes, lines, dests) {{
        Reloc::Complete::mk(tables{i}, index{i}, named{i}, position, parts)
    }}

    theorem length: lines.bytes().len() = {row["length"]} {{
        rw(parts.assembled, parts.length); Refl()
    }}

    theorem program(
        own: Rights, bias: Linear, sound: Rights::Sound(own),
        cpu: CPU::Supports(features, own), held: own.Holds(bias + region.pc(), bytes),
    ): Program(own, bias + region.pc(), lines) {{
        checked.program(bias := bias, sound, cpu, held)
    }}

    theorem installed(
        own: Rights, bias: Linear, sound: Rights::Sound(own), cpu: CPU::Supports(features, own),
        loaded: plan.Loaded(abi, object, region, addresses, own, bias),
    ): Program(own, bias + region.pc(), lines) {{
        checked.from_object(sound, cpu, loaded)
    }}

    theorem destinations: targets(lines, 0) = {row["targets"]} {{ parts.edges }}

    theorem branches: internal(lines) = {relocate_code.truth(row["internal"])} {{ {proof} }}
}}"""


def modules(data, row, name, stem, count=330, limit=1450):
    require(not row["skip"] and "relocation" in row, "expected a full linked interval")
    key = lift_code.symbol(row)
    prefix = f"namespace C::Object::Lift::{name} {{\n"
    header = lift_code.imports([row]) + "import examples::c::object::partition;\n"

    if row["internal"]:
        header += "import examples::c::object::starts;\n"

    def wrap(body, prev=None):
        base = f"export import self::{prev};\n" if prev else ""
        return base + header + "\n" + prefix + body + "\n}\n"

    terms = [f'    fn abi → Target {{ Target::{row["abi"]} }}', bytes_term("object", data),
             *relocate_code.sections([row], data), relocate_code.values([row]), section(row, key)]
    prev = stem + "_base"
    files = {prev: wrap("\n\n".join(terms))}
    slices = list(ranges(row, min(count, 230), min(limit, 1160)) if row["internal"] else ranges(row, count, limit))
    for i, (lo, hi, lines) in enumerate(slices):
        p = stem + "_part" + str(i)
        files[p] = wrap(segment(cut(row, lo, hi, lines), key, i), prev)
        prev = p
    files[stem] = wrap(combined(row, key, len(slices)), prev)
    return files


def controls(out, data, row):
    """Require a failing proof of adjacency when even one part is reused."""
    import lift
    from field_checks import refuses
    from k1 import check

    folder = out / "controls"
    folder.mkdir()
    stem = row["proof"]
    src = modules(data, row, lift.label([row]), stem)[stem].replace("import self::", "import super::")
    path = folder / "unchanged.hthr"
    path.write_text(src)
    check(path, seconds=600)
    failures = []

    def reject(key, old, new, goal, marker, stop=None):
        text = src
        if stop:
            text = text.split("    theorem " + stop)[0] + "}\n}\n"
        require(old in text and new != old, "unchanged control " + key)
        refuses(folder / (key + ".hthr"), text.replace(old, new, 1), goal, marker=marker)
        failures.append(key)

    reject("repeat", "Part1::part", "Part0::part", "parts", "Reloc::Parts::join", "checked")
    reject("order", "Part0::part, Part1::part", "Part1::part, Part0::part", "parts",
           "Reloc::Parts::join", "checked")
    reject("omit", "Reloc::Parts::join(Part0::part, Part1::part)", "Part1::part", "parts", "Part1::part", "checked")
    reject("size", f'len() = {row["length"]}', f'len() = {row["length"] + 1}', "length", "Refl()", "program")
    changed = [row["targets"][0] ^ 1, *row["targets"][1:]] if row["targets"] else [0]
    reject("targets", f'= {row["targets"]}', f'= {changed}', "destinations", "parts.edges", "branches")
    print(f'Rejected {len(failures)} changes to the joined proof for {row["name"]}', flush=True)
    return failures
