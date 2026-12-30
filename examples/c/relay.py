"""Propose a direct linked caller for a checked pair of member reads."""

import re

from accessors import ID
from check import literal
from linked_image import Image
from read import Unsupported, sha256, source_text


UNARY = re.compile(rb"^[ \t]*(?P<body>(?:const\s+)?" + ID + rb"(?:\s*\*\s*|\s+)(?P<name>" + ID +
                   rb")\s*\(\s*(?:const\s+)?" + ID + rb"\s*\*\s*" + ID +
                   rb"\s*\)\s*\{\s*return\b[^;{}#]*;\s*\})", re.M)


def read(path, name):
    data = path.read_bytes()
    bodies = [m for m in UNARY.finditer(data) if m["name"].decode() == name]
    if len(bodies) != 1:
        raise Unsupported(f"expected a single expanded unary definition of {name} in {path}")
    body = bodies[0]
    return body["body"], {"path": str(path.resolve()), "sha256": sha256(data), "name": name,
                          "interval": list(body.span("body")), "definition_sha256": sha256(body["body"])}


def code(image, name, count):
    pc = image.address(name)
    at, data = image.block(pc, count, b"CODE")
    return {"function": name, "address": pc, "offset": at, "bytes": data.hex()}


def observe(path, name, first, second):
    target = first["profile"]
    image = Image(path, target)
    site = image.address(name)
    _, prefix = image.block(site, 1, b"CODE")
    if target == "mingw":
        form, back, length = "shadow", 9, 21
    elif target != "linux":
        raise Unsupported(f"unsupported caller profile {target}")
    elif prefix == b"\x50":
        form, back, length = "push", 6, 15
    else:
        form, back, length = "adjust", 9, 21
    caller = code(image, name, length)
    data = bytes.fromhex(caller["bytes"])
    call = int.from_bytes(data[back - 4:back], "little", signed=True)
    jump = int.from_bytes(data[-4:], "little", signed=True)
    if min(call, jump) < 0:
        raise Unsupported("this rule needs two forward branches")
    inner = code(image, first["name"], first["code_bytes"])
    outer = code(image, second["name"], second["code_bytes"])
    return {**image.identity(), "form": form, "call": call, "jump": jump,
            "start": caller, "inner": inner, "outer": outer}


def section(s):
    return f"""Relay::Section::mk({s["address"]}, {literal(bytes.fromhex(s["bytes"]))})"""


def terms(name, body, first, second, obs, scope="Together", inner="Enter", outer="Leave"):
    return f"""
namespace C::{scope} {{
{source_text("caller", body)}

    fn plan → Relay::Plan {{
        Relay::Plan::mk(Relay::Form::{obs["form"]}, {obs["call"]}, {obs["jump"]},
            Relay::Caller::mk(b"{name}", Expanded::caller), first, second)
    }}

    fn link → Relay::Link {{
        Relay::Link::mk(
            {section(obs["start"])},
            {section(obs["inner"])},
            {section(obs["outer"])})
    }}

    theorem linked: Relay::Evidence(plan, link, {inner}::object, {outer}::object,
        {first["values"]}, {second["values"]})
    {{
        Relay::Evidence::mk(checked, Refl(), Code::encoded([], Relay::code(plan.form, plan.call, plan.jump), Refl()),
            Refl(), Refl(), Refl(), Refl(), Refl())
    }}
}}
"""


def attach(proof, path, name, image, first, second):
    body, selected = read(path, name)
    obs = observe(image, name, first, second)
    claim = "import examples::c::relay::run;\n" + proof + terms(name, body, first, second, obs)
    record = {"certificate": "C::Together::linked", "contract": "C::Relay::Evidence::run",
              "caller": selected, "link": obs}
    return claim, record
