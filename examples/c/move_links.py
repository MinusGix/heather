"""Extract the complete linked interval for each unedited provider.

The symbol and section map in the executable still come from objdump.
Heather compares all bytes, accounts for every change with a relocation
in the archive member and uses one load address for all the blocks.
"""

from pathlib import Path

from check import bytes_term
from k1 import require
from linked_image import Image
from move_region import SELECT


def original(case, data):
    part = case["region"]
    offset = case["file_offset"] - case["at"] + part["at"]
    return data[offset:offset + part["extent"]]


def differences(case, before, after):
    return [case["region"]["at"] + i for i, (a, b) in enumerate(zip(before, after, strict=True)) if a != b]


def observe(row, data, path, caller, digest):
    case = row["window"]
    part = case["region"]
    image = Image(Path(path), row["profile"])
    start = image.address(case["symbol"])
    pc = start + part["at"] - case["start"]
    offset, linked = image.block(pc, part["extent"], b"CODE")
    identity = image.identity()
    require(identity["sha256"] == digest, "different executable")
    edits = differences(case, original(case, data), linked)
    return dict(**identity, caller=caller, start=start, address=pc, offset=offset, bytes=linked.hex(), edits=edits)


def collect(row, data, clients):
    linked = [observe(row, data, item["link"][-1], item["caller"], item["image_sha256"])
              for item in clients if item["provider"] == row["driver"] and item["version"] == "loop"]
    require(sorted(item["caller"] for item in linked) == ["clang", "gcc"], "expected two callers")
    return linked


def comparison(case, data, caller, linked):
    after = "after_" + caller
    positions = differences(case, original(case, data), linked)
    return f"""{bytes_term(after, linked)}

    fn positions_{caller} → List<ℕ> {{ {positions} }}

    theorem changed_{caller}: Object::Patch::changes(raw, {after}, region.at) = positions_{caller} {{ Refl() }}

    theorem patches_{caller}: positions_{caller}.all(λ i =>
        Object::Patch::covered(abi, object, tables, i).unwrap_or(false)) = true {{ Refl() }}

    theorem evidence_{caller}: region.Linked(raw, {after}, positions_{caller}) {{
        ⟨Refl(), Refl(), changed_{caller}, patches_{caller}⟩
    }}"""


def proofs(row, data, compiler, exit_pc):
    case = row["window"]
    text = [bytes_term("raw", original(case, data))]
    require(sorted(item["caller"] for item in row["links"]) == ["clang", "gcc"], "expected two callers")
    for item in row["links"]:
        caller = item["caller"]
        again = observe(row, data, item["image"], caller, item["sha256"])
        require(again == {k: v for k, v in item.items() if k != "theorem"}, "changed linked bytes or locations")
        text.append(comparison(case, data, caller, bytes.fromhex(item["bytes"])))
        text.append(f"""    theorem with_{caller}(
        own: Rights, v: View, sound: Rights::Sound(own),
        loaded: own.Holds(v.rip, after_{caller}),
        data: Object::Shift::Initial(own, v),
        ready: {compiler}::Ready(own, abi, data.addr(), data.g, data.n, v),
    ): Eventually(own, {SELECT}::Conforms(own, v, data, group, {exit_pc}), v) {{
        guarded(own, v, sound, region.linked(evidence_{caller}, own, v.rip, loaded), data, ready)
    }}""")
    return "\n\n".join(text)
