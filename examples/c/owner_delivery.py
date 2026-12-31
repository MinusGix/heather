"""Check the caller's argument registers, function address and transfer to uv_async_init."""

import re

from k1 import require
from owner_linked import SITE, body, callee, checked, object_code, piece


def locate(row, name):
    values = row["relocation"]["values"]
    fields = row["relocation"]["fields"]
    indices = {v["symbol"] for v in values if v["name"] == name}
    matches = [f["at"] for f in fields if f["symbol"] in indices]
    require(len(matches) == 1, f"expected one reference to {name}")
    return matches[0] - row["start"]


def selection(row):
    image = checked(row)
    address = locate(row, "uv_async_init")
    pointer = locate(row, "uv__work_done")
    index = next((i for i, r in enumerate(row["lines"]) if r["offset"] == address - 1), -1)
    require(index >= 3, "missing uv_async_init call")
    lines = row["lines"][index-3:index+1]
    start = lines[0]["offset"]
    lea = next((r for r in lines if r["offset"] == pointer - 3), None)
    require(lea is not None and len(lea["bytes"]) == 14, "unexpected callback address")
    holder = re.fullmatch(r"mov\s+%(r[a-z0-9]+),%r(?:di|cx)", lines[-2]["hint"])
    require(holder is not None, "missing source register for the loop")
    disp = int.from_bytes(bytes.fromhex(lea["bytes"])[3:], "little", signed=True) % 2**64
    call = callee(row, image, "uv_async_init", address)
    destination = callee(row, image, "uv__work_done", pointer)
    delta = (call[0] - (row["linked"]["address"] + start)) % 2**64
    return lines, holder[1], lea["offset"] - start, disp, call, destination, delta


def delivery(name, row, side):
    lines, holder, at, disp, call, destination, delta = selection(row)
    dest, sym, index = call
    work, symbol, field = destination
    end = lines[-1]["offset"] + 5 - lines[0]["offset"]
    label = name + side + "Parent"
    layout = f"Source::Owner::Measured::{name}::layout"
    pointer = "Refl()" if not at else f"cong_fn(λ (x: Linear) => x + bv({disp}, 64), Linear::plus_plus(v.rip, {at}, 7))"
    caller = 'b"uv_loop_init"'
    return f"""{object_code(row, label)}

namespace C::Object::Work::Observed::{name}::{side}::Parent {{
{body(row, label)}

{piece(row, label, lines, caller)}

    fn route → Reloc::Route {{ Reloc::Route::mk(body, part, {dest}, {sym}, {index}) }}

    fn sender → Sender {{ Sender::mk(route, λ v => v.gpr.{holder}, {work}, {at}, {disp}, {end}, {delta}) }}

    theorem to_init: Reloc::To(route, {caller}, {SITE}.reg.init, sender.next, sender.delta) {{
        Reloc::To::mk(inside, Refl(), Refl(),
            Reloc::Call::mk(Refl(), Reloc::Reference::mk(Refl(), Refl(), Refl())), Refl())
    }}

    theorem send: sender.Runs({layout}) {{
        λ own v p slot land => Program::run(own := own, base := v.rip, lines := code, p, [{delta}],
            Sent(sender, {layout}, v), 0, v, Linear::plus_zero(v.rip).symm,
            λ us => (Rights::writing(begin(v).down(), 8, slot), (land,
                Sent::mk(Refl(), Refl(), Refl(), {pointer}, Refl(), Refl(), Refl()))))
    }}

    theorem delivery: Delivery(sender, {caller}, {SITE}, {layout}) {{
        Delivery::mk({symbol}, {field}, to_init, Reloc::Reference::mk(Refl(), Refl(), Refl()), Refl(), send)
    }}
}}
"""
