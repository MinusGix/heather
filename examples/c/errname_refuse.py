"""Require independently changed linked intervals to fail at the affected K1 proof."""

from copy import deepcopy

import errname_cover
import errname_default
import errname_header
import errname_object
import errname_tables
from check import bytes_term, literal
from field_checks import refuses
from k1 import check, require


def flip(row, field):
    data = bytearray.fromhex(row[field]["raw"])
    data[-1] ^= 1
    row[field]["raw"] = data.hex()


def arms(out, links, platform):
    layouts = {i["paths"]["build"]: i["paths"] for i in links
               if i["version"] == "forward" and i["platform"] == platform}
    gcc, clang = (layouts["gcc"], layouts["clang"]) if platform == "linux" else (layouts["mingw"], layouts["winclang"])
    first = next(a for a in gcc["arms"] if a["moves"])
    shared = next(a for a in clang["arms"] if a["branch"]["raw"].startswith("e9"))
    parts = [errname_cover.HEADER.replace("import self::routes;\n", "")]
    for i, (build, row) in enumerate(((gcc, first), (clang, shared))):
        parts.append(errname_cover.shared(i, dict(build=build["build"], arms=[row])))
    positive = out / "arms.hthr"
    positive.write_text("\n".join(parts))
    check(positive, seconds=600)
    bad = []
    for name, layout, base in [
        ("code", gcc, first), ("address", gcc, first), ("text", gcc, first),
        ("restore", gcc, first), ("successor", gcc, first),
        ("jump", clang, shared), ("to", clang, shared), ("setup", clang, shared),
    ]:
        row = deepcopy(base)
        if name == "address":
            row["literal"]["pc"] += 1
        elif name == "restore":
            row["moves"] = False
        elif name == "successor":
            row["branch"]["pc"] += 1
        elif name == "to":
            row["setup"]["pc"] += 1
        else:
            flip(row, {"code": "head", "text": "literal", "jump": "branch", "setup": "setup"}[name])
        # A changed jump displacement must still reach the independently measured destination.
        text = errname_cover.shared(0, dict(build=layout["build"], arms=[row]))
        refuses(out / ("arm_" + name + ".hthr"), parts[0] + text, "checked")
        bad.append(name)
    print("Rejected", len(bad), "changes to measured error-name arms", flush=True)
    return bad


def proof(item, *, paths=False):
    """Use the parsed positive control's actual switch for all miss checks."""
    path = item["paths"]
    lead = item["header"]["lead"]
    program = "Source::ErrName::Control::program"
    return f"""import self::original;
import examples::c::errname::caller;
{errname_header.IMPORTS}
namespace C::Object::ErrName::Caller0 {{
    fn build → Build {{ Build::{path['build']} }}
    fn caller → Build {{ build }}
}}
{errname_tables.shared(0, path)}
namespace C::Object::ErrName::Caller0 {{
{errname_header.instructions("lead", lead)}
{errname_header.paths(path["build"], lead) if paths else ""}

{errname_default.missing(program, item["platform"])}

{errname_default.instructions(item["print"], "tables", program)}
}}
"""


def divert(path, table):
    """Replace a default cell by a valid signed displacement to a named case."""
    grid = path["tables"][table]
    rows = grid["rows"]
    index = rows.index(path["default"])
    dest = next(x for x in rows if x != path["default"])
    offset = dest - grid["table"]["pc"]
    raw = bytearray.fromhex(grid["table"]["raw"])
    raw[4 * index:4 * index + 4] = offset.to_bytes(4, "little", signed=True)
    grid["table"]["raw"] = raw.hex()
    rows[index] = dest


def bound(out, base):
    # Change the instruction, decoded operand and generated branch
    # predicate together. All three agree. The source domain must fail.
    item = deepcopy(base)
    lead = item["header"]["lead"]
    step = next(s for s in lead["lines"] if s["text"].startswith("cmp eax,"))
    imm = int(step["text"].split(",")[1], 0)
    data = bytes.fromhex(step["data"])
    require(data == bytes([0x83, 0xf8, imm]), "expected a short comparison")
    step["text"] = f"cmp eax,{imm + 1:#x}"
    step["data"] = bytes([0x83, 0xf8, imm + 1]).hex()
    lead["block"]["raw"] = "".join(s["data"] for s in lead["lines"])
    goal, witness = (("step24", "v.gpr.rdi = 0") if base["platform"] == "linux"
                     else ("step6", "v.gpr.rcx = 4294963275"))
    refuses(out / "dispatch_bound.hthr", proof(item, paths=True), goal, "tables.system.code", witness,
            marker="bv_decide: the goal can be false")


def dispatch(out, links, platform):
    # Clang uses separate exits for the named and default cases.
    base = next(r for r in links if r["version"] == "forward" and r["platform"] == platform
                and r["paths"]["build"] in {"clang", "winclang"})
    positive = out / "dispatch.hthr"
    positive.write_text(proof(base, paths=True))
    check(positive, seconds=600)
    bound(out, base)
    bad = ["bound"]
    for name in ("guard", "index", "base", "system", "resolver", "start", "block", "text",
                 "address", "site", "dest", "resume", "exit"):
        item = deepcopy(base)
        path, data = item["paths"], item["print"]
        goal = "instructions"
        if name == "guard":
            lead = item["header"]["lead"]
            compare = next(step for step in lead["lines"] if step["op"] == "cmp")
            raw = bytearray.fromhex(lead["block"]["raw"])
            raw[compare["offset"] + len(bytes.fromhex(compare["data"])) - 1] ^= 1
            lead["block"]["raw"] = raw.hex()
            goal = "lead_checked"
        elif name == "index":
            flip(path["tables"][0], "code")
            goal = "system_ok"
        elif name == "base":
            path["tables"][1]["rel"] += 4
            goal = "resolver_ok"
        elif name in {"system", "resolver"}:
            divert(path, int(name == "resolver"))
            goal = "missing"
        elif name == "start":
            data["block"]["pc"] += 1
        elif name == "address":
            data["text"]["pc"] += 1
        elif name == "dest":
            data["dest"] += 1
        elif name == "resume":
            data["exit"] = item["image"]["exit"]
            require(data["exit"]["pc"] != base["print"]["exit"]["pc"], "same exit")
        else:
            flip(data, name)
        refuses(out / ("dispatch_" + name + ".hthr"), proof(item), goal)
        bad.append(name)
    print("Rejected", len(bad), "changes to dispatch and formatting", flush=True)
    return bad


def installed(out, record, index):
    """Keep the entire caller and compare independently measured pieces with it."""
    originals = [link for link in record["links"] if link["version"] == "forward"]
    item, row = next((link, r) for link, r in zip(originals, record["intervals"], strict=True)
                     if link["caller"] == index)
    table = item["paths"]["tables"][0]
    call = item["image"]["calls"][0]
    code = bytes.fromhex(row["linked"]["bytes"])
    pc = row["linked"]["address"]

    def proposal(grid=table, addr=call["pc"], raw=code):
        return f"""import examples::c::errname::positions;
import x86::Thread::Decoded;
namespace C::Object::ErrName::Control {{
{bytes_term("bytes", bytes(raw))}
    fn routine → Fragment {{ Fragment::mk({pc}, bytes) }}
    fn instruction → Fragment {{ Fragment::mk({addr}, {literal(bytes.fromhex(call["instruction"]))}) }}
    fn build → Build {{ Build::{item["paths"]["build"]} }}
{errname_tables.grid("system", grid)}

    theorem inside: Grid::Inside(routine, system) {{
        Grid::Inside::mk({errname_object.PART}, Refl())
    }}

    theorem included: routine.Part(instruction) {{ {errname_object.PART} }}
}}"""

    positive = out / "placed.hthr"
    positive.write_text(proposal())
    check(positive, seconds=600)
    # Change a signed entry and its representation together. The
    # table still agrees with its words but points outside the caller.
    bad = deepcopy(table)
    bad["table"]["raw"] = "ffffff7f" + bad["table"]["raw"][8:]
    refuses(out / "outside.hthr", proposal(grid=bad), "inside")
    changed = bytearray(code)
    changed[call["pc"] - pc + 1] ^= 1
    refuses(out / "displaced.hthr", proposal(raw=changed), "included")
    refuses(out / "moved.hthr", proposal(addr=call["pc"] + 1), "included")
    print("Rejected an out-of-range table target and two changes to call placement", flush=True)
    return ["outside", "displaced", "moved"]
