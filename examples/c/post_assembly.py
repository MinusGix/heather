"""Propose the inlined queue insertion and idle branch in linked uv_queue_work."""

import re

import owner_linked
import queue_assembly as asm
from submit_assembly import object_module

from k1 import require
import metrics_assembly
from owner_linked import pair
import publish_assembly as publish
import submit_assembly as front

IMPORTS = publish.IMPORTS + """import examples::c::post::binding;
import x86::Thread::Compare;
"""


def disp(z):
    m = re.search(r"(-?0x[0-9a-f]+)\(%rip\)", z["hint"])
    require(m, "expected a RIP-relative data access")
    return front.displacement(int(m[1], 0))


def relative(z):
    return f"Reloc::Relative::mk({z['offset']}, {front.end(z) - z['offset']}, {disp(z)})"


def normalize(z):
    op, args = (z["hint"].split() + [""])[:2]
    if op in {"mov", "cmpl"} and "(%rip)" in args:
        address = (f"Address(seg = Seg::ds, origin = AddrOrigin::rip, disp = {disp(z)}, "
                   "addressSize = Size16Up::b64)")
        src, dst = args.split(",")
        if op == "cmpl" and src == "$0x0":
            return ("Instr::arithmetic(Arithmetic::cmp(Size::b32, "
                    f"TwoOperands::mem({address}, RegImm::imm(bv(0, 32)))))")
        if op == "mov" and dst in ("%rax", "%eax"):
            return f"Asm::load(Size::b{64 if dst == '%rax' else 32}, Gpr::rax, {address})"
        if op == "mov" and src in ("%r12", "%rbx", "%rdi", "%rsi"):
            return f"Asm::store(Size::b64, {address}, Gpr::{src[1:]})"
    if (op, args) == ("test", "%eax,%eax") or op == "jne":
        return metrics_assembly.normalize(z)
    return publish.normalize(z)


def parts(row):
    prev = publish.parts(row)
    lines = row["lines"]
    i = lines.index(prev["call"]) + 1
    j = next(k for k in range(i, len(lines)) if lines[k]["hint"].split()[0] in ("jne", "je"))
    body = lines[i:j + 1]
    branch = body[-1]
    require(all(normalize(z) for z in body), "unrecognized insertion instruction")
    raw = bytes.fromhex(branch["bytes"])
    require(len(raw) == 2 and raw[0] in (0x74, 0x75), "expected a short conditional jump")
    fall = front.end(branch)
    take = fall + int.from_bytes(raw[1:], "little", signed=True)
    wake, skip = (take, fall) if raw[0] == 0x75 else (fall, take)
    refs = [z for z in body if "(%rip)" in z["hint"]]
    require(len(refs) == 4, "expected references to wq and idle_threads")
    write, = [z for z in refs if z["hint"].split()[1].startswith("%")]
    idle, = [z for z in refs if "%eax" in z["hint"] or z["hint"].startswith("cmpl")]
    require(refs[2:] in ([write, idle], [idle, write]), "unexpected count or store")
    return dict(prev=prev, pool=refs[0], get=refs[1], put=write, idle=idle,
                early=idle["offset"] < write["offset"], wake=wake, skip=skip,
                offsets={z["offset"] for z in body}, branch=branch)


def descriptor(row, p):
    return publish.descriptor(row, p["prev"]) + f"""
    fn edit → Edit {{
        Edit::mk({str(p['early']).lower()}, {relative(p['pool'])}, {relative(p['get'])},
            {relative(p['put'])}, {relative(p['idle'])}, {p['wake']}, {p['skip']})
    }}
"""


def path(p):
    steps = ["h.next", "h.read", "h.prev", "h.last"]
    ready = "Chosen::mk(Refl(), Refl(), h.up, Refl(), Refl(), "
    if p["early"]:
        steps.extend(["h.idle", "h.set"])
        yes = "Inr(⟨Metrics::gcc_no(n, branch), Refl()⟩)"
        no = "Inl(⟨Metrics::gcc_yes(n, branch), Refl()⟩)"
    else:
        steps.extend(["h.set", "h.idle"])
        yes = "Inl(⟨Compare::equal(n, bv(0, 32), branch), Refl()⟩)"
        no = "Inr(⟨Compare::unequal(n, bv(0, 32), branch), Refl()⟩)"
    steps += [f"λ branch => {ready}{choice})" for choice in (yes, no)]
    return f"""
    theorem insert: edit.Runs(prefix, middle, features, lines) {{
        λ own pc z program h => {{
            let n := edit.count(prefix, middle, pc, z);
            c_resume(own := own.using(features), base := pc, lines := lines, program, [edit.skip, edit.wake],
                Chosen(prefix, middle, edit, pc, z), middle.lock.next, z, h.here,
                λ us => {pair(steps)})
        }}
    }}
"""


def targets(row, p):
    points = {key: front.memory(row, p[key], "wq", member)
              for key, member in [("pool", 0), ("get", 8), ("put", 8)]}
    points["idle"] = front.memory(row, p["idle"], "idle_threads")
    return dict(**points, wake=p["wake"], skip=p["skip"], early=p["early"])


def binding(row, p, build):
    t = targets(row, p)
    src = "Source::Posting::Observed::" + build
    return f"""
    fn pool → Pool {{
        Pool::mk(Source::Submit::Observed::{build}::source, {src}::source, {src}::helpers, site, next,
            edit, {front.bss(t["pool"])}, {front.bss(t["idle"])},
            {front.access(t["pool"])}, {front.access(t["get"])},
            {front.access(t["put"])}, {front.access(t["idle"])})
    }}

    theorem decision: CheckedPool(pool) {{
        CheckedPool::mk(ready, {src}::parsed, by c_bss(b"wq"), by c_bss(b"wq"), by c_bss(b"wq"),
            by c_bss(b"idle_threads"), Refl(), Refl(), Edit::exact(insert, exact))
    }}
"""


def proof(row, p, label, build):
    prev = p["prev"]
    return "\n".join([descriptor(row, p), front.path(prev["first"]), front.binding(row, prev["first"], label, build),
                      publish.path(prev), publish.binding(row, prev, build), path(p), binding(row, p, build)])


def through(p):
    return p["offsets"] | p["prev"]["offsets"] | p["prev"]["first"]["offsets"]


def machine(name, build, rows):
    sections = [IMPORTS, "import self::post;\nimport self::objects;\n"]
    for side, row in rows.items():
        label = "Submission" + name + side
        p = parts(row)
        offsets = through(p)
        terms = asm.code_blocks(row, label, lambda z: normalize(z) if z["offset"] in offsets else None)
        sections.append(f"""
namespace C::Object::Submit::Observed::{name}::{side} {{
{owner_linked.body(row, label)}
{terms.replace("concat(", "Detach::concat(")}
{proof(row, p, label, build)}
}}
""")
    return "\n".join(sections)
