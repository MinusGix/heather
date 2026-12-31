"""Propose address equations and executions for positive, live realloc calls."""

from pathlib import Path

from check import literal
from k1 import require
from linked_image import Image
from pool_build import relative, storage
from pool_proof import body, source
from resize import definitions, tag
from resize_build import symbols


IMPORTS = """import examples::c::grow::exercise;
import x86::Thread::Encoded;
import x86::Thread::Decoded;
import x86::Thread::Image;
import x86::Thread::Features;"""


def select(row):
    image = Image(Path(row["exe"]["image"]), "linux")
    require(image.identity() == row["exe"], "changed allocator executable")
    addr, names = symbols(image)
    table = storage(image)
    require(addr == row["site"]["address"] and names == row["site"]["symbols"]
            and table == row["site"]["storage"], "changed data placement")
    entry = image.address("uv__realloc")
    callee = image.address("bank_realloc")
    clang = row["library"] == "clang"
    head_at, head = image.block(entry, 14 if clang else 11, b"CODE")
    slot = relative(entry, head, 8 if clang else 7, 12 if clang else 11, addr + 8)
    return image, dict(library=row["library"], compiler=row["allocator"], exe=row["exe"],
                       wrapper=entry, allocator=addr, callback=callee, storage=table,
                       slot=slot, head=head.hex(), head_offset=head_at)


def inline(row):
    image, facts = select(row)
    require(row["allocator"] == "gcc", "expected the inline copy")
    entry = facts["callback"]
    pos, code = image.block(entry, 93, b"CODE")
    fields = [(40, 0), (47, 16), (71, 16), (78, 8), (85, 0)]
    disps = [relative(entry, code, i + 3, i + 7, facts["storage"] + field) for i, field in fields]
    return dict(**facts, body=code.hex(), body_offset=pos, relative=disps)


def inputs(folder, data, allocators):
    sections = [IMPORTS, "namespace C::Resize::Library {"]
    for group in data["inputs"].values():
        sections += definitions(folder, group["library"])
    sections.append("}")
    for driver in allocators:
        sections.append(source("Provider_" + driver, body(data["inputs"][driver]["allocator"])))
    return sections


def fields(row):
    numbers = ", ".join(hex(row[key]) for key in ("wrapper", "allocator", "callback", "storage"))
    clang = str(row["library"] == "clang").lower()
    return f"""    fn route → Banks::Grow::Route {{ Banks::Grow::Route::mk({clang}, {row["slot"]}) }}

    fn q → Banks::Grow::Image {{
        Banks::Grow::Image::mk({numbers},
            {literal(bytes.fromhex(row["head"]))}, {literal(bytes.fromhex(row["body"]))})
    }}

    theorem wrapper: Banks::Grow::Wrapper(route, q) {{
        ⟨Refl(), Code::right_with([], route.prefix(),
            Code::decoded(route.prefix(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())), Refl()⟩
    }}"""


def proposal(row):
    return f"""    fn plan → Banks::Grow::Plan {{
        Banks::Grow::Plan::mk({", ".join(map(str, row["relative"]))})
    }}"""


def pair(row, data):
    lib, cc = row["library"], row["compiler"]
    key = tag(data["inputs"][lib]["library"])
    a, b = f"Resize::Library::{key}", f"Provider_{cc}::Expanded::banks"
    return f"""namespace C::Store::Dynamic::Bank::Machine::Grow::From_{lib} {{
{fields(row)}

{proposal(row)}

    theorem resolved: Banks::Grow::Linked(plan, q) {{
        ⟨Refl(), Code::encoded([Feature::cmov], plan.gcc(), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl()⟩
    }}

    theorem checked: Certificate({a}, {b}, plan, route, q) {{
        ⟨certify({a}, {b}, Provider_{cc}::parsed, {a}_proof), wrapper, resolved⟩
    }}

    theorem client: Example::ResizeCall::Tested({a}, {b}, plan, route, q) {{
        ⟨checked, ⟨Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl()⟩⟩
    }}
}}"""


def proof(folder, data, rows):
    parts = inputs(folder, data, ["gcc"])
    parts.extend(pair(r, data) for r in rows)
    return "\n\n".join(parts) + "\n"
