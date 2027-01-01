"""Relate a proposed edit to both of the linked work callbacks, up to the lock."""

from pathlib import Path
import re

from check import literal
from field_checks import refuses
from k1 import require
import lift_code
from linked_image import Image
import owner_clients
import owner_source


IMPORTS = """import examples::c::owner::versions;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::Pieces;
import x86::Thread::Ranges;
import x86::Thread::View::{ View };
"""

SITE = "Source::Owner::Measured::site"


def checked(row):
    link = row["linked"]
    file = Path(row["file"])
    exe = Path(link["image"])
    name = row["name"]
    require(owner_clients.load(file, name, exe, Path(link["map"])) == row, f"different evidence for {name}")
    image = Image(exe, row["target"])
    require(link["address"] == image.address(name), f"wrong entry for {name}")
    return image


def callee(row, image, name, pos):
    fields = row["relocation"]["fields"]
    candidates = [(i, r) for i, r in enumerate(fields) if r["at"] == row["start"] + pos]
    require(len(candidates) == 1, f"expected one relocation at {pos} of {row['name']}")
    index, field = candidates[0]
    expect = image.address(name)
    require(any(v["symbol"] == field["symbol"] and v["via"] == field["via"]
                and v["name"] == name and v["address"] == expect for v in row["relocation"]["values"]),
            f"wrong destination for {name}")
    return expect, field["symbol"], index


def pair(terms):
    items = list(terms)
    while len(items) > 1:
        last = items.pop()
        items[-1] = f"({items[-1]}, {last})"
    return items[0]


def object_code(row, label, *, expose_bytes=False):
    return lift_code.unit(label, Path(row["file"]).read_bytes(), [row], expose_bytes=expose_bytes)


def body(row, label):
    obj = f"Lift::{label}"
    fn = obj + "::" + lift_code.symbol(row)
    return f"""    fn body → Reloc::Body {{
        Reloc::Body::mk({obj}::abi, {obj}::object, {fn}::interval,
            {obj}::addresses, {fn}::features, {fn}::lines)
    }}"""


def piece(row, label, lines, caller):
    require(lines and all(not z["features"] for z in lines), "expected a basic instruction path")
    entry = row["linked"]["address"]
    at = lines[0]["offset"]
    raw = [bytes.fromhex(z["bytes"]) for z in lines]
    code = ",\n            ".join(f"Lift::candidate([], {literal(b)}).get(Triv)" for b in raw)
    fn = f"Lift::{label}::{lift_code.symbol(row)}"
    return f"""    fn code → Code {{
        [
            {code},
        ]
    }}

    fn part → Reloc::Piece {{
        Reloc::Piece::mk({entry}, {at}, Fragment::mk({entry + at}, {literal(b''.join(raw))}), code)
    }}

    theorem inside: Reloc::InBody(body, {caller}, part) {{
        Reloc::InBody::mk({fn}::checked, Refl(), Refl(), Refl(),
            Fragment::Part::mk(Refl(), Refl()), Refl(),
            Fragment::Checked::mk(Refl(), Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl())))
    }}"""


def schedule(row):
    """Propose a frame using disassembler hints. Runs checks it against decoded bytes."""
    lines, pushes, reserve = [], [], []
    for z in row["lines"]:
        lines.append(z)
        hint = z["hint"]
        if hint.startswith("call"):
            break
        push = re.fullmatch(r"push\s+%(r[a-z0-9]+)", hint)
        if push:
            pushes.append("v.gpr." + push[1])
        sub = re.fullmatch(r"sub\s+\$(0x[0-9a-f]+),%rsp", hint)
        if sub:
            reserve.append(int(sub[1], 16))
    require(lines and lines[-1]["hint"].startswith("call") and len(reserve) == 1,
            "expected a frame reservation and a direct call")
    return lines, pushes, reserve[0]


def carried(row):
    """Propose the base and mutex held across the lock, both verified by Runs."""
    lines, _, _ = schedule(row)
    register = "rdi" if row["abi"] == "sysv" else "rcx"
    args = [a[1] for z in lines if (a := re.fullmatch(r"mov\s+%(\w+),%" + register, z["hint"]))]
    ref = re.search(r"\(%(\w+)\)", row["lines"][len(lines)]["hint"])
    require(ref and len(args) == 1, "expected a saved base and a register argument")
    return ref[1], args[0]


def projection(register):
    if register in {"rdi", "rsi"}:
        return "extra." + register
    require(register in {"rbx", "rbp", "r12", "r13", "r14", "r15"}, "volatile register")
    return "saved." + register


def nonvolatile(abi):
    return ["rbx", "rbp", "r12", "r13", "r14", "r15"] + (["rdi", "rsi"] if abi == "windows" else [])


def preserved(row, pushes):
    return [r for r in nonvolatile(row["abi"]) if "v.gpr." + r not in pushes]


def prefix(name, row, version):
    image = checked(row)
    lines, pushes, reserve = schedule(row)
    end = lines[-1]["offset"] + 5
    dest, sym, index = callee(row, image, "uv_mutex_lock", end - 4)
    delta = row["targets"][0]
    changed = version == "changed"
    base, mutex = map(projection, carried(row))
    disp = "bv(path.target, 64)" if changed else "(bv(path.target, 64) - bv(path.member, 64))"
    side = "After" if changed else "Before"
    label = name + side
    ns = f"Source::Owner::Measured::{name}"
    method = "stored" if changed else "subtract"
    which = "replacement" if changed else "original"
    source = f"{ns}::source"
    req = ["q.spills." + "right." * j + "left" for j in range(len(pushes))]
    if changed:
        req.append("Rights::reading(frame.slot(path, v), 8, q.read(Refl()))")
    req.extend(["Rights::writing(frame.before(v).down(), 8, q.call)", "q.lands",
                "Arrived::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl())"])
    return f"""{object_code(row, label)}

namespace C::Object::Work::Observed::{name}::{side} {{
{body(row, label)}

{piece(row, label, lines, SITE + ".reg.work")}

    fn route → Reloc::Route {{ Reloc::Route::mk(body, part, {dest}, {sym}, {index}) }}

    fn path → Store::Subobject::Path {{ {ns}::layout.path }}

    fn frame → Prologue {{
        Prologue::mk(Target::{row["abi"]}, Store::Subobject::Method::{method},
            λ v => [{", ".join(pushes)}], {reserve}, {end}, {delta},
            λ saved extra => ({base} + {disp}, {mutex}),
            λ saved extra => [{", ".join(map(projection, preserved(row, pushes)))}])
    }}

    fn instance → Callback {{ Callback::mk(route, frame) }}

    theorem to_lock: Reloc::To(route, {SITE}.reg.work, {SITE}.lock, frame.next, frame.delta) {{
        Reloc::To::mk(inside, Refl(), Refl(),
            Reloc::Call::mk(Refl(), Reloc::Reference::mk(Refl(), Refl(), Refl())), Refl())
    }}

    theorem stack: Frame(frame) {{ Frame::mk(le_of_leb(Refl()), λ _ => Refl()) }}

    theorem run: frame.Runs(path, code) {{
        λ own v p q => Program::run(own := own, base := v.rip, lines := code, p, [{delta}],
            Arrived(frame, path, v), 0, v, Linear::plus_zero(v.rip).symm, λ us => {pair(req)})
    }}

    theorem linked: Linked({source}.input({source}.{which}), {SITE}, {ns}::layout, instance) {{
        Linked::mk({ns}::{version}, to_lock, Refl(), Refl(), stack, run)
    }}
}}
"""


def comparison(p):
    name = p["name"]
    ns = f"Source::Owner::Measured::{name}"
    return f"""
namespace C::Object::Work::Observed::{name} {{
    theorem versions: Versions({ns}::source, {SITE}, {ns}::measured, {ns}::layout,
        Before::instance, After::instance)
    {{
        Versions::mk({ns}::edit, Before::linked, After::linked, Refl())
    }}
}}
"""


def imports(pairs):
    rows = [r["pool"] for p in pairs for r in p["programs"].values()]
    source = owner_source.proposal(pairs)
    start = source.index("namespace ")
    headers = (IMPORTS + lift_code.imports(rows) + source[:start]).strip().splitlines()
    return "\n".join(dict.fromkeys(h for h in headers if h.startswith("import "))) + "\n\n" + source[start:]


def proposal(pairs):
    parts = [imports(pairs)]
    for p in pairs:
        parts.extend(prefix(p["name"], p["programs"][k]["pool"], k) for k in ("original", "changed"))
        parts.append(comparison(p))
    return "\n".join(parts)


def corrupt(p, version):
    """Keep the original positive claims. Also ask for altered facts at the same sites."""
    r = p["programs"][version]["pool"]
    text = imports([p]) + prefix(p["name"], r, version)
    content = [text.rstrip()[:-1]]
    names = []

    def reject(goal, tag, substitutions):
        claim = text.split("    theorem " + goal + ":", 1)[1].split("\n\n", 1)[0]
        for old, new in substitutions:
            require(old in claim, (goal, tag, old))
            claim = claim.replace(old, new)
        label = "wrong_" + tag
        content.append(f"    theorem {label}:{claim}\n")
        names.append(label)

    reject("to_lock", "function", [(SITE + ".lock", 'b"uv_mutex_unlock"')])
    reject("to_lock", "position", [("frame.next", "frame.next + 1")])
    reject("to_lock", "target", [("frame.delta", "frame.delta + 1")])
    for key in ("index", "sym", "dest"):
        content.append(f"    fn other_{key} → Reloc::Route {{ route with {{ {key} = route.{key} + 1 }} }}\n")
        reject("to_lock", key, [("route,", f"other_{key},")])
    _, regs, reserve = schedule(r)
    regs[0] = "v.gpr.rax"
    content.append(f"""    fn swapped → Prologue {{
        frame with {{ spills = λ v => [{", ".join(regs)}] }}
    }}

    fn longer → Prologue {{ frame with {{ reserve = {reserve + 16} }} }}

    fn lost_base → Prologue {{
        frame with {{ carry = λ a b => (a.r13, frame.carry(a, b).snd) }}
    }}

    fn lost_lock → Prologue {{
        frame with {{ carry = λ a b => (frame.carry(a, b).fst, a.r13) }}
    }}

    fn field → Store::Subobject::Path {{ path with {{ target = path.target + 8 }} }}

    fn moved → Store::Subobject::Path {{ path with {{ back = path.back + 8 }} }}
""")
    reject("run", "register", [("frame", "swapped")])
    reject("run", "base", [("frame", "lost_base")])
    reject("run", "retained", [("frame", "lost_lock")])
    reject("run", "reserve", [("frame", "longer")])
    reject("run", "mutex", [("path", "field")])
    if version == "changed":
        reject("run", "load", [("path", "moved")])
    else:
        content.append("    fn interior → Store::Subobject::Path { path with { member = path.member + 8 } }\n")
        reject("run", "member", [("path", "interior")])
    return names, "\n".join(content) + "}\n"


def controls(folder, pairs):
    folder.mkdir()
    rejected = {}
    for p in pairs:
        for version in ("original", "changed"):
            label = p["name"] + "_" + version
            names, text = corrupt(p, version)
            refuses(folder / (label + ".hthr"), text, names)
            rejected[label] = names
            print(label, "rejected", len(names), "changes to the call and stack", flush=True)
    return rejected


def report(row):
    """Index the actual addresses and stack sizes in the generated proof."""
    lines, regs, reserve = schedule(row)
    pos = lines[-1]["offset"]
    dest, sym, index = callee(row, checked(row), "uv_mutex_lock", pos + 1)
    return dict(entry=row["linked"]["address"], object_sha256=row["object_sha256"],
                instructions=len(row["lines"]), fields=len(row["relocation"]["fields"]),
                call=pos, destination=dest, symbol=sym, field=index, prefix=len(lines),
                registers=[s.removeprefix("v.gpr.") for s in regs], reserve=reserve,
                carried=list(carried(row)), depth=8 * (len(regs) + 1) + reserve)
