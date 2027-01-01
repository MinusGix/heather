"""Follow the wake-up decision through all actual call sites, pops and returns."""

import owner_linked
from owner_linked import pair
from k1 import require
import post_assembly as insert
from post_assembly import normalize, object_module
import queue_assembly as asm
import return_assembly
import submit_assembly as front

IMPORTS = insert.IMPORTS + """import examples::c::post::resolve;
"""


def walk(lines, start, goal):
    """Only unconditional jumps are expected between these stops."""
    steps = []
    current = start
    while True:
        z = lines.get(current)
        require(z is not None and z not in steps, "missing instruction or unexpected loop")
        steps.append(z)
        op = z["hint"].split()[0]
        if op == goal:
            return steps
        require(op not in {"call", "ret"}, "unexpected call or return")
        current = front.end(z)
        if op == "jmp":
            raw = bytes.fromhex(z["bytes"])
            require(raw[0] in (0xeb, 0xe9), "expected a short or near jump")
            current += int.from_bytes(raw[1:], "little", signed=True)


def parts(row):
    prev = insert.parts(row)
    lines = {z["offset"]: z for z in row["lines"]}
    signal = walk(lines, prev["wake"], "call")
    quiet = walk(lines, prev["skip"], "call")
    sent = walk(lines, front.end(signal[-1]), "call")
    fast = walk(lines, front.end(quiet[-1]), "ret")
    slow = walk(lines, front.end(sent[-1]), "ret")
    body = signal + quiet + sent + fast + slow
    require(all(normalize(z) for z in body), "unknown instruction in submission tail")
    return dict(row=row, prev=prev, signal=signal, quiet=quiet, sent=sent, fast=fast, slow=slow,
                offsets={z["offset"] for z in body})


def unary(row, code, symbol):
    arg = "Work::Argument::retained"
    if "(%rip)" in code[-2]["hint"]:
        arg = "Work::Argument::address(" + front.relative(code[-2]) + ")"
    return f"Work::Unary::mk({front.edge(row, code[-1], symbol)}, {arg})"


def descriptor(row, p):
    return insert.descriptor(row, p["prev"]) + end_block(row, p)


def end_block(row, p):
    return f"""
    fn leave → Exit {{
        Exit::mk({unary(row, p["signal"], "uv_cond_signal")},
            {unary(row, p["quiet"], "uv_mutex_unlock")},
            {unary(row, p["sent"], "uv_mutex_unlock")})
    }}
"""


def passing(p, name, start, k, title):
    term = front.via(k + ".edge.delta", "by c_unary(h.fst, h.snd, arg := by c_argument)")
    return f"""
    theorem {title}: Routine::Segment(lines, features, {start}, [{k}.edge.delta],
        λ own pc z => (z.flags.df = false) × Returning::At(own, {k}.edge, pc, z.gpr.rsp),
        Work::Passing(frame, middle.keep(), {k}))
    {{
        λ own pc z h us => {front.redirects(p[name], term)}
    }}
"""


def call(p, name, start):
    k = "leave." + name
    return passing(p, name, start, k, name + "_path") + f"""
    theorem {name}: {k}.Runs(frame, middle.keep(), {start}, features, lines) {{
        λ own pc z program here up room => Routine::continue_at({name}_path, own, pc, z, program, here, (up, room))
    }}
"""


def restore(p, name, start):
    first = p["prev"]["prev"]["first"]
    proof, steps, done = return_assembly.pops(
        p["row"], first["pushes"], p[name][:-1], "frame")
    steps.append(f"Work::Status::mk({done}, c_xor_int(z.gpr.rax))")
    return f"""
    theorem {name}_path(
        own: Rights, pc: Linear, v, z: View,
        sp: z.gpr.rsp = frame.sp(v), up: z.flags.df = false,
        h: Work::Home(own, v, frame.spills(v), z.mem), stay: frame.stable(v, z),
    ): Program::Paths(own.using(features), pc, lines, [], Work::Status(frame.abi, 0, v, z), {start}, z) {{
        {proof}
        λ us => {front.redirects(p[name], pair(steps))}
    }}

    theorem {name}: frame.Returns({start}, 0, features, lines) {{
        λ own pc v z program here sp up h stay =>
            Program::follow(Path::Targets::supply, own := own.using(features), base := pc, lines := lines,
                program, [], Work::Status(frame.abi, 0, v, z), {start}, z, here,
                {name}_path(own, pc, v, z, sp, up, h, stay))
    }}
"""


def path(p):
    slow = restore(p, "slow", "leave.sent.edge.next") if p["fast"] != p["slow"] else ""
    return "".join([call(p, "signal", "edit.wake"), call(p, "quiet", "edit.skip"), call(p, "sent", "leave.signal.edge.next"),
                    restore(p, "fast", "leave.quiet.edge.next"), slow, f"""
    theorem paths: Paths(prefix, middle, edit, leave, features, lines) {{
        Paths::mk(signal, quiet, sent, fast, {"slow" if slow else "fast"})
    }}
"""])


def arguments(row, p):
    refs = {}
    for key, name in [("signal", "cond"), ("quiet", "mutex"), ("sent", "mutex")]:
        z = p[key][-2]
        refs[key] = front.memory(row, z, name) if "(%rip)" in z["hint"] else None
    require(refs["signal"] is not None, "missing address of cond")
    return refs


def binding(row, p):
    args = arguments(row, p)

    def check(key):
        item = args[key]
        arg = (f'⟨{front.access(item)}, by c_bss(b"{item["name"]}")⟩' if item else "Refl()")
        name = "uv_cond_signal" if key == "signal" else "uv_mutex_unlock"
        return f'Site::mk(by c_call(b"{name}"), Refl(), {arg})'

    after = "without" if p["quiet"][-1] == p["sent"][-1] else check("sent")
    return f"""
    fn cond → Reloc::Bss {{ {front.bss(args["signal"])} }}

    theorem notify: Site(site, leave.signal, b"uv_cond_signal", b"cond", cond, false) {{
        {check("signal")}
    }}

    theorem without: Site(site, leave.quiet, b"uv_mutex_unlock", b"mutex", next.mutex, true) {{
        {check("quiet")}
    }}

    theorem with_signal: Site(site, leave.sent, b"uv_mutex_unlock", b"mutex", next.mutex, true) {{
        {after}
    }}

    theorem exit: CheckedExit(pool, leave, cond) {{
        CheckedExit::mk(notify, without, with_signal, Paths::exact(paths, exact))
    }}
"""


def machine(name, build, rows):
    sections = [IMPORTS, "import self::post;\nimport self::objects;\n"]
    for side, row in rows.items():
        label = "Submission" + name + side
        p = parts(row)
        # Check the proposed decoding even for unused alignment NOPs.
        terms = asm.code_blocks(row, label, normalize)
        sections.append(f"""
namespace C::Object::Submit::Observed::{name}::{side} {{
{owner_linked.body(row, label)}
{terms.replace("concat(", "Detach::concat(")}
{insert.proof(row, p["prev"], label, build)}
{end_block(row, p)}
{path(p)}
{binding(row, p)}
}}
""")
    return "\n".join(sections)
