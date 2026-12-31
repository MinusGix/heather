"""Attach the proved x86 paths and the direct calls to the measured build."""

from pathlib import Path

from check import literal
from k1 import require
from lift_code import symbol
from strings_clients import sites


def selected(item, row):
    observed = item["observed"]
    image = Path(observed["image"])
    fresh = sites(image, row["profile"] == "mingw")
    require(all(observed[k] == v for k, v in fresh.items()), "different linked calls")
    if item["version"] != "forward":
        return []
    body = observed["loaded"]
    raw = bytes.fromhex(body["bytes"])
    start = body["offset"]
    require(image.read_bytes()[start:start + len(raw)] == raw, "changed linked function")
    return [dict(caller=item["caller"], image=observed["image"], dest=observed["address"],
                 body_offset=start, body=body["bytes"], **s) for s in observed["calls"]]


def name(i, row):
    return f"Strings{i}::{symbol(row['function'])}"


def member(i, row):
    f = "Strings::Form::" + row["driver"]
    pos = row["function"]["offset"]
    return f"""namespace C::Object::Lift::{name(i, row)} {{
    theorem instructions: lines = {f}.code(abi) {{ Refl() }}

    theorem member: Strings::Member(abi, {f}, Source::Strings::Build{i}::input, object, features) {{
        Strings::Member::mk(site, {pos}, Source::Strings::Build{i}::parsed,
            {{ rw(-instructions); checked }})
    }}
}}"""


def route(i, row, j, site):
    f = "Strings::Form::" + row["driver"]
    rel = int.from_bytes(bytes.fromhex(site["instruction"])[1:], "little", signed=True) % 2 ** 64
    call = literal(bytes.fromhex(site["instruction"]))
    body = literal(bytes.fromhex(site["body"]))
    return f"""namespace C::Object::Lift::{name(i, row)}::Route{j} {{
    fn link → Strings::Site {{
        Strings::Site::mk({site["pc"]}, {site["dest"]}, {rel}, {call}, {body})
    }}

    theorem instruction: AsmLine::Right(Relay::call(link.rel)) {{
        (Code::decoded([Relay::call(link.rel)], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
    }}

    theorem branch: bv(link.pc + (5 + link.rel), 64) = bv(link.dest, 64) {{ Refl() }}

    theorem measured: link.instruction = Relay::call(link.rel).bytes {{ Refl() }}

    theorem function: link.bytes = {f}.code(abi).bytes() {{ Refl() }}

    theorem linked: Strings::Linked(abi, {f}, Source::Strings::Build{i}::input, object, features, link) {{
        Strings::Linked::mk(member, instruction, branch, measured, function)
    }}
}}"""
