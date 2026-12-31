"""Bind the typed functions and both callback entries to each linked image."""

from pathlib import Path

from check import literal
from k1 import require
from linked_image import Image
from pool_build import measure
from read import sha256, source_text
from resize import definitions, dispatch, tag


IMPORTS = """import examples::c::pool::exercise;
import x86::Thread::Decoded;
import x86::Thread::Image;"""


def body(info):
    data = Path(info["expanded"]).read_bytes()
    part = data[slice(*info["span"])]
    require(sha256(data) == info["input_sha256"] and sha256(part) == info["definitions_sha256"],
            "changed allocator input")
    return part


def source(name, data):
    return f"""namespace C::Store::Dynamic::Bank::{name} {{
{source_text("banks", data)}

    theorem parsed: Body::Imported(Expanded::banks) {{ Refl() }}
}}"""


def handler(row, site):
    clang = str(row["allocator"] == "clang").lower()
    arm = site["malloc"]
    free = site["free"]
    offsets = ", ".join(map(str, [*arm["relative"], free["relative"]]))
    return f"""    fn plan → Banks::Plan {{
        Banks::Plan::mk({row["windows"]}, {clang}, {offsets})
    }}

    fn handler → Banks::Site {{
        Banks::Site::mk({site["storage"]:#x}, {site["handler"]:#x}, {free["entry"]:#x},
            {literal(bytes.fromhex(arm["bytes"]))}, {literal(bytes.fromhex(free["bytes"]))})
    }}

    theorem placed: Banks::Match(plan, handler) {{
        ⟨Refl(), Refl(),
            Code::decoded(plan.malloc(), Refl(), λ _ _ => Refl(), λ _ _ => Refl()),
            Code::decoded(plan.release(), Refl(), λ _ _ => Refl(), λ _ _ => Refl()),
            Refl(), Refl(), Refl(), Refl()⟩
    }}"""


def pair(builds, row):
    lib = builds[row["library"]]["library"]
    allocator = builds[row["allocator"]]["allocator"]
    image = Image(Path(row["exe"]["image"]), lib["profile"])
    site = row["site"]
    require(image.identity() == row["exe"] and measure(image, lib, allocator) == site, "changed linked executable")
    name = row["library"] + "_" + row["allocator"]
    key = tag(lib)
    provider = "Store::Dynamic::Bank::Provider_" + row["allocator"]
    entries = dispatch({**lib, **site}, exercise=False)
    code = handler({**row, "windows": str(lib["profile"] == "mingw").lower()}, site)
    return "\n\n".join([
        f"namespace C::Resize::Machine::Pair_{name} {{", *entries, code,
        f"""    theorem combined: Store::Dynamic::Bank::Certified(Library::{key}, {provider}::Expanded::banks) {{
        Store::Dynamic::Bank::certify(Library::{key}, {provider}::Expanded::banks, {provider}::parsed,
            Library::{key}_proof)
    }}

    theorem checked: Store::Dynamic::Bank::Machine::Certificate(Library::{key}, {provider}::Expanded::banks,
        {key}_form, {key}_site, plan, handler) {{
        ⟨combined, {key}_wrapper, placed, Refl()⟩
    }}

    fn pair → Store::Dynamic::Bank::Machine::Example::Pair {{
        Store::Dynamic::Bank::Machine::Example::Pair::mk({key}_site, handler)
    }}

    theorem client: Store::Dynamic::Bank::Machine::Example::Checked(Library::{key}, {provider}::Expanded::banks,
        {key}_form, plan, pair) {{
        ⟨checked, ⟨Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), le_of_leb(Refl())⟩⟩
    }}""", "}"])


def proof(out, report):
    builds = report["inputs"]
    lines = [IMPORTS, "namespace C::Resize::Library {"]
    for b in builds.values():
        lines += definitions(out, b["library"])
    lines.append("}")
    for name, b in builds.items():
        lines.append(source("Provider_" + name, body(b["allocator"])))
    for row in report["images"]:
        lines.append(pair(builds, row))
    return "\n\n".join(lines) + "\n"
