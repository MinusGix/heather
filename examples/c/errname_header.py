"""Propose decoded entry tests and verify the path conditions against processor flags."""

from pathlib import Path
import re

from check import literal
from dispatch_image import listing
from errname_arms import LAYOUT
from errname_cover import decoded
from errname_input import NAME
from errname_link import group
from errname_path import block, fragment
from k1 import require
from linked_image import Image

IMPORTS = """import examples::c::errname::late;
import examples::c::dispatch::path;
import std::core::option;
import std::data::list::list;
import std::tactic::bv_decide;
import x86::Thread::View::{ View };
import x86::Thread::Shows;
import x86::Thread::Steps::{ Eventually };
import x86::Thread::Decoded;
import x86::Thread::Ranges;
import x86::Thread::Asks;
import x86::Thread::Eager;
import x86::Thread::Pieces;
import x86::Thread::Path;
import x86::Thread::Act;
import x86::Thread::Fetch;
import x86::Thread::Image;
import x86::Thread::Asm;
import x86::State::Regs;
import x86::Syntax::Operand;
import x86::Syntax::General;
import x86::Syntax::Instr;
"""


def section(image, body, start, size):
    part = block(image, body["pc"] + start, size)
    lines = [r for r in body["lines"] if start <= r["offset"] < start + size]
    require("".join(r["data"] for r in lines) == part["raw"], "split instruction")
    return dict(block=part, lines=lines)


def measure(item):
    im = item["image"]
    image = Image(Path(im["image"]), item["platform"])
    body = listing(image, NAME)
    build = item["paths"]["build"]
    length = {"gcc": 0x9c, "clang": 0xa6, "mingw": 0x4b, "winclang": 0x43}[build]
    require(body["pc"] == im["entry"] and image.identity()["sha256"] == im["sha256"], "different header")
    result = {"lead": section(image, body, 0, length)}
    if build == "gcc":
        result["last"] = section(image, body, 0x860, 12)
    return result


def instruction(step, data):
    # Closed operand terms save the conversion checker from decoding
    # the same branch on each visit. Check them against the raw bytes.
    op = step["op"]
    conditions = {"ja": "above", "jb": "below", "jns": "nonNegative", "jge": "greaterOrEqual",
                  "jl": "less", "jle": "lessOrEqual", "je": "equal", "jne": "notEqual"}
    if op in conditions:
        end = step["offset"] + len(bytes.fromhex(step["data"]))
        delta = (step["target"] - end) % 2**64
        return f"Asm::jcc(Cond::{conditions[op]}, bv({delta}, 64))"
    if op == "cmp":
        left, imm = step["text"].split()[1].split(",")
        reg = {"ecx": "rcx", "edi": "rdi", "eax": "rax"}[left]
        return f"Asm::cmpImm(Size::b32, Gpr::{reg}, {int(imm, 0)})"
    if op == "lea" and "eax," in step["text"]:
        m = re.fullmatch(r"lea eax,\[(rcx|rdi|r9)\+(0x[0-9a-f]+)\]", step["text"])
        require(m, "expected a word index")
        addr = f"Asm::after(Gpr::{m[1]}, {int(m[2], 0)})"
        return f"Instr::move(Move::lea(Size16Up::b32, Gpr::rax, {addr}))"
    return f"Object::Frame::line({data}).get(Triv).instr"


def instructions(name, part):
    lines = part["lines"]
    proposals = []
    for step in lines:
        data = literal(bytes.fromhex(step["data"]))
        proposals.append(f'    fn pc{step["offset"]} → AsmLine {{ AsmLine::mk({data}, {instruction(step, data)}) }}')
    text = "\n".join(proposals)
    code = name + "Code"
    return text + f"""
    fn {name} → Fragment {{ {fragment(part["block"])} }}

    fn {code} → Code {{ [{", ".join("pc"+str(r["offset"]) for r in lines)}] }}

    theorem {name}_checked: {name}.Checked({code}) {{ {decoded(code)} }}"""


def update(live, line):
    op, text = line["op"], line["text"]
    if op == "lea":
        m = re.fullmatch(r"lea eax,\[(?:rcx|rdi|r9)\+(0x[0-9a-f]+)\]", text)
        require(m, "unrecognized index")
        live["eax"] = f"(x + bv({int(m[1], 16)}, 32))"
    elif op in ("test", "cmp"):
        left, right = text.split()[1].split(",")
        if op == "test":
            require(left == right, "unexpected test")
            right = "0"
        live["flags"] = live[left], f"bv({int(right, 0)}, 32)"
    else:
        require(op in ("push", "mov", "sub"), f"unknown operation before selection {text}")


def predicate(live, op):
    a, b = live["flags"]
    return {
        "je": f"{a}.eq_bit({b})",
        "jne": f"! {a}.eq_bit({b})",
        "jl": f"{a}.signed_lt_bit({b})",
        "jle": f"! {b}.signed_lt_bit({a})",
        "jge": f"! {a}.signed_lt_bit({b})",
        "jns": f"! {a}.sign_bit()",
        "jb": f"{a}.unsigned_lt_bit({b})",
        "ja": f"{b}.unsigned_lt_bit({a})",
    }[op]


def paths(build, lead):
    first, second, miss, direct = LAYOUT[build]
    gates = {first: "system", second: "resolver"}
    exits = {v: k for k, v in direct.items()}
    stops = sorted({first, second, miss, *exits} | ({0x860} if build == "gcc" else set()))
    lines = {step["offset"]: step for step in lead["lines"]}
    decls, proofs = [], []
    entry = "own: Rights, v: View, bias: Linear, us: ℕ → Undefined, e: Entry(build,tables,header,own,v,bias)"
    common = "own,v,bias,us,e"
    late = build == "gcc"
    post = "Late::Result(tables,v,bias)" if late else "tables.Stop(build,v,bias)"
    win = build in ("mingw", "winclang")
    extra = "⟨Refl(), Refl()⟩" if win else "()"
    frame = f"⟨⟨Refl(), Refl(), Refl(), Refl(), Refl(), {extra}⟩, Refl()⟩"

    def finish(at):
        ctx = f"Context::mk({frame}, by bv_decide, Refl())"
        if late and at == 0x860:
            return f"Inr(Late::Pending::mk({ctx}, Refl(), Refl(), by bv_decide, by bv_decide, by bv_decide))"
        if at in gates:
            loc = f"e.site({at}, tables.{gates[at]}.code, Refl())"
            final = f"Indexed::mk({ctx}, {loc}, by bv_decide, Refl())"
            if at == first:
                result = f"Inl(⟨by bv_decide, {final}⟩)"
            else:
                result = f"Inr(⟨by bv_decide, Inl(⟨by bv_decide, {final}⟩)⟩)"
        else:
            if win:
                loc = f"e.direct({at}, Refl())"
            elif at == miss:
                loc = f"e.direct({at}, build.ordinary(build.key(v), by bv_decide))"
            else:
                key = exits[at] % 2**32
                loc = f"e.direct({at}, {{ have key: build.key(v) = {key} := by bv_decide; rw(key); Refl() }})"
            result = f"Inr(⟨by bv_decide, Inr(⟨by bv_decide, Landed::mk({ctx}, {loc}, Refl())⟩)⟩)"
        return f"Inl({result})" if late else result

    def visit(at, state, fuel, guards, live):
        live = live.copy()
        n = len(decls)
        decls.append(f"    fn s{n}(v: View, us: ℕ → Undefined) → View {{ {state} }}")
        h = "".join(f", h{j}: check{j}(build.key(v)) = {bit}" for j, bit in guards)
        values = "".join(f", h{j}" for j, _ in guards)
        call = f"step{n}({common}{values})"
        start = f"s{n}(v, us)" if n else "v"
        if at in stops:
            result = finish(at)
            proofs.append(f"""    theorem step{n}({entry}{h}): {post}({start}) {{
        {result}
    }}""")
            return call

        state = start
        k = at
        left = fuel
        while True:
            require(left > 0, "unexpected cycle")
            left -= 1
            row = lines[k]
            end = k + len(bytes.fromhex(row["data"]))
            if row["op"].startswith("j"):
                test = predicate(live, row["op"])
                decls.append(f"    fn check{n}(x: u32) → Bool {{ {test} }}")
                proofs.append(f"""    theorem bit{n}(v: View, us: ℕ → Undefined):
        check{n}(build.key(v)) = Dispatch::condition(pc{k}, {state})
    {{ by bv_decide }}""")

                def branch(target, bit):
                    view = f"{state}.at(v.rip + bv({target}, 64))"
                    nxt = visit(target, view, left, [*guards, (n, bit)], live)
                    if bit == "true" and target not in lines:
                        nxt = f"(e.low({target}, le_of_leb(Refl())), {nxt})"
                    return f"λ bit => {{ have h{n} := bit{n}(v, us).trans(bit); {nxt} }}"

                first_half = branch(row["target"], "true")
                second_half = branch(end, "false")
                result = f"({first_half},\n            {second_half})"
                break
            update(live, row)
            state = f"Dispatch::after(pc{k}, us({left}), v.rip + bv({end}, 64), {state})"
            k = end
            require(k not in stops, "expected a final conditional jump")
        if not at:
            result = f"(Rights::writing(v.down(), 8, e.push), {result})"
        proofs.append(f"""    theorem step{n}({entry}{h}):
        Path::Asks(own, leadCode, {stops}, v.rip, {post}, {fuel}, us, [], {at},
            leadCode.from({at}), State::of({start}))
    {{
        {result}
    }}""")
        return call

    first_call = visit(0, "v", len(lines), [], {"ecx": "x", "edi": "x"})
    result = f"""Program::run(own := own, base := v.rip, lines := leadCode, pg, {stops},
                {post}, 0, v, Linear::plus_zero(v.rip).symm, λ us => {first_call})"""
    if late:
        result = f"""have path := {result};
            have final: Program(own, v.rip + bv(0x860, 64), Late::code) := {{
                rw(e.site(0x860, last, Refl()));
                last.program(sound, code := Late::code, last_checked, e.held.snd.fst)
            }};
            Late::finish(e, le_of_leb(Refl()), final, path)"""
    checks = f"""    theorem checks: header.Dispatches(build,tables) {{
        λ own v bias sound e => {{
            have pg := e.first(part := lead, code := leadCode, Refl(), lead_checked, e.held.fst, sound);
            {result}
        }}
    }}"""
    pieces = "[lead, last]" if late else "[lead]"
    common_code = f"    fn header → Header {{ Header::mk({pieces}, {max(stops)}) }}"
    return "\n\n".join([common_code, *decls, *proofs, checks])


def shared(i, item):
    build = item["paths"]["build"]
    parts = item["header"]
    code = instructions("lead", parts["lead"])
    if "last" in parts:
        code += f"""

    fn last → Fragment {{ {fragment(parts['last']['block'])} }}
    theorem last_checked: last.Checked(Late::code) {{ {decoded("Late::code")} }}"""
    return f"""namespace C::Object::ErrName::Caller{i} {{
{code}

{paths(build, parts["lead"])}
}}"""


def proposal(links, providers):
    parts = ["import self::tables;\nimport examples::c::errname::machine;\n" + IMPORTS]
    seen = {}
    for item in links:
        if item["version"] != "forward":
            continue
        i = item["caller"]
        if i in seen:
            require(item["header"] == seen[i], "entry tests changed with the copy provider")
        else:
            seen[i] = item["header"]
            parts.append(shared(i, item))
        ns = f"ErrName::Caller{i}"
        parts.append(f"""namespace {group(item, providers[item["copy"]])} {{
    theorem named: ErrName::Function(caller, pair, {ns}::tables, rows, {ns}::header) {{
        ErrName::Function::mk({ns}::checks, destinations)
    }}
}}""")
    return "\n\n".join(parts) + "\n"
