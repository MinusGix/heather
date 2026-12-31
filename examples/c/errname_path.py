"""Measure executable intervals along each path through the public caller."""

from check import literal
from k1 import require


def block(image, pc, size, kind=b"CODE"):
    offset, data = image.block(pc, size, kind)
    require(len(data) == size, "incomplete interval")
    return dict(pc=pc, offset=offset, raw=data.hex())


def displacement(data):
    return int.from_bytes(data, "little", signed=True)


def jump(image, pc):
    # Only an unconditional direct transfer changes the successor here.
    # The instruction after any proposed fallthrough must itself check.
    op = image.block(pc, 1, b"CODE")[1][0]
    width = {0xeb: 2, 0xe9: 5}.get(op, 0)
    frag = block(image, pc, width)
    delta = displacement(bytes.fromhex(frag["raw"])[1:])
    return dict(**frag, to=pc + width + delta)


def returns(image, sites, target):
    exits = []
    for site in sites:
        start = site["pc"] + len(bytes.fromhex(site["instruction"]))
        edge = jump(image, start)
        site["resume"] = edge
        exits.append(edge["to"])
    require(len(set(exits)) == 1, "expected a shared return sequence")
    return block(image, exits[0], 5 if target == "linux" else 9)


def fragment(part):
    return f'Fragment::mk({part["pc"]}, {literal(bytes.fromhex(part["raw"]))})'


def operation(edge):
    data = bytes.fromhex(edge["raw"])
    if not data:
        return "Jump::fall"
    tag = {0xeb: "short", 0xe9: "near"}[data[0]]
    return f"Jump::{tag}({displacement(data[1:]) % 2**64})"


def build(item, caller):
    if item["platform"] == "windows":
        return "mingw" if caller["driver"] == "gcc" else "winclang"
    return caller["driver"]


def setup(item, caller, form):
    i, j = item["caller"], item["copy"]
    return f"""
    fn caller → ErrName::Build {{ ErrName::Build::{build(item, caller)} }}

    fn pair → ErrName::Link {{
        ErrName::Link::mk(Source::ErrName::Build{i}::input, Source::ErrName::Build{i}::program,
            Source::Strings::Build{j}::input, Source::Strings::Build{j}::Edited::input, {form}, object, features)
    }}

    fn finish → Fragment {{ {fragment(item['image']['exit'])} }}

    theorem restored: finish.Checked(caller.exit()) {{
        Fragment::Checked::mk(Refl(), caller.decoded)
    }}"""


def transfer(name):
    return f"""Jump::Checked::mk(
                Fragment::Checked::mk(Refl(),
                    Code::decoded({name}.code(), Refl(), λ _ _ => Refl(), λ _ _ => Refl())), Refl())"""


def invoke(site):
    end = site["resume"]
    return f"""
        fn invocation → ErrName::Invoke {{
            ErrName::Invoke::mk(site, {fragment(end)}, {operation(end)}, finish)
        }}

        theorem returns: ErrName::Invoke::Checked(caller, pair, invocation) {{
            ErrName::Invoke::Checked::mk(route, Refl(), {transfer("invocation.jump")}, restored)
        }}"""
