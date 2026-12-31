"""Attach the proved x86 paths and the direct calls to the measured build."""

from pathlib import Path

from check import literal
from field_checks import refuses
from k1 import check, require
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


def measured(row, site):
    f = "Strings::Form::" + row["driver"]
    rel = int.from_bytes(bytes.fromhex(site["instruction"])[1:], "little", signed=True) % 2 ** 64
    call = literal(bytes.fromhex(site["instruction"]))
    body = literal(bytes.fromhex(site["body"]))
    return f"""    fn link → Strings::Site {{
        Strings::Site::mk({site["pc"]}, {site["dest"]}, {rel}, {call}, {body})
    }}

    theorem instruction: AsmLine::Right(Relay::call(link.rel)) {{
        (Code::decoded([Relay::call(link.rel)], Refl(), λ _ _ => Refl(), λ _ _ => Refl())).fst
    }}

    theorem branch: bv(link.pc + (5 + link.rel), 64) = bv(link.dest, 64) {{ Refl() }}

    theorem measured: link.instruction = Relay::call(link.rel).bytes {{ Refl() }}

    theorem function: link.bytes = {f}.code(abi).bytes() {{ Refl() }}"""


def route(i, row, j, site):
    f = "Strings::Form::" + row["driver"]
    return f"""namespace C::Object::Lift::{name(i, row)}::Route{j} {{
{measured(row, site)}

    theorem linked: Strings::Linked(abi, {f}, Source::Strings::Build{i}::input, object, features, link) {{
        Strings::Linked::mk(member, instruction, branch, measured, function)
    }}
}}"""


def controls(out, row):
    site = row["routes"][0]

    def proposal(**changes):
        return f"""import examples::c::strings::link;
import x86::Thread::Image;
import x86::Thread::Fetch;
namespace C::Object::Lift::Control {{
    fn abi → Target {{ Target::{row["function"]["abi"]} }}

{measured(row, {**site, **changes})}
}}
"""

    positive = out / "unchanged.hthr"
    positive.write_text(proposal())
    check(positive, seconds=600)
    retargeted = bytearray.fromhex(site["instruction"])
    retargeted[1] ^= 1
    result = []
    for key, field, changed, theorem in [
        ("target", "dest", site["dest"] + 1, "branch"),
        ("opcode", "instruction", "e9" + site["instruction"][2:], "measured"),
        ("displacement", "instruction", retargeted.hex(), "branch"),
        ("callee", "body", "c3" + site["body"][2:], "function"),
    ]:
        require(changed != site[field], "unchanged link control")
        refuses(out / (key + ".hthr"), proposal(**{field: changed}), theorem)
        result.append(key)
    print("Rejected", len(result), "changes to the linked call", flush=True)
    return result
