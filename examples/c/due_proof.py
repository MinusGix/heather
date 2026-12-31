"""Select proof terms for a pair of nested unsigned fields and a time comparison."""

from pathlib import Path

from check import bytes_term, literal
from due_select import NAME
from flag_proof import fragments
from footprint import IMPORTS as FRAME
from k1 import check, heather, require
import object_tables
from read import sha256


IMPORTS = FRAME.replace("examples::c::frame::machine", "examples::c::due::machine") + """
import examples::c::zobject::code;
import x86::Thread::Asm;
import x86::Syntax::Operand;
import x86::Syntax::Instr;
import std::core::result::{ Result };
"""


def prepare(row):
    names = ", ".join(f'b"{n}"' for n in row["source_fields"]["names"])
    values = row["measurement"]["values"]
    require(len(values) == 21, "expected three field measurements")
    x, p, y = (values[i:i + 7] for i in range(0, 21, 7))

    def selection(v):
        return ("Field::Selection::mk(" + ", ".join(map(str, v[:5])) +
                ", le_of_leb(Refl()), le_of_leb(Refl()), le_of_leb(Refl()))")

    order = "Inl" if p[2] < x[2] else "Inr"
    return f"""    fn abi → Target {{ Target::{row["abi"]} }}

    fn paths → Source::Fields::Names {{ Source::Fields::Names::mk({names}) }}

    fn first → List<ℕ> {{ {x} }}
    fn link → List<ℕ> {{ {p} }}
    fn second → List<ℕ> {{ {y} }}

    fn shape → Source::Fields::Shape {{
        Source::Fields::Shape::mk({selection(x)}, {selection(p)}, {selection(y)},
            Refl(), Refl(), {order}(le_of_leb(Refl())))
    }}

    theorem measured: Source::Fields::Measured(shape, first, link, second) {{
        Source::Fields::Measured::mk(Refl(), Refl(), Refl())
    }}"""


def source(unit, changed):
    guard, proof = ("past", "changed") if changed else ("due", "original")
    return f"""{fragments(unit, unit["source_fields"])}

    fn src → Source::Fields::Input {{
        Source::Fields::Input::mk(Expanded::outer_type, Expanded::inner_type,
            Expanded::direct, Expanded::link, Expanded::nested, Expanded::body)
    }}

    theorem parsed: src.read(paths) = Some(Source::Fields::delay(Source::Fields::{guard})) {{ Refl() }}

    theorem meaning: SourceProof(src, paths) {{
        SourceProof::mk(Source::Fields::delay(Source::Fields::{guard}), parsed, Source::Fields::{proof})
    }}"""


def execute(row, unit):
    m = unit["machine"]
    require(m["effect"] in ("comparison", "subtraction", "reverse_comparison"), m["effect"])
    extra = "()" if row["abi"] == "sysv" else "⟨Refl(), Refl()⟩"
    x = "Due::word(v, direct(abi, shape, v))"
    y = "Due::word(v, nested(abi, shape, v))"
    old = ", v.gpr.rax" if m["effect"] == "subtraction" else ""
    return f"""    theorem run: Execution(abi, shape, code) {{
        λ own v p g access => Program::run(own := own, base := v.rip, lines := code, p, [],
            Returned(abi, v, Source::Fields::remaining({x}, {y})),
            0, v, Linear::plus_zero(v.rip).symm, λ us =>
              (Rights::reading(pointer(abi, shape, v).start, 8, access.link),
               (Rights::reading(direct(abi, shape, v).start, 8, access.x),
                (Rights::reading(nested(abi, shape, v).start, 8, access.y),
                 (Rights::reading(v.gpr.rsp, 8, g.readable),
                  (g.lands, Returned::mk(Frame::Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
                    Refl(), Refl(), {extra}), Due::{m["effect"]}({x}, {y}{old}))))))))
    }}"""


def instruction(data):
    """Shorten conversion for common encodings. Every hint must re-encode to its own bytes."""
    raw = literal(bytes.fromhex(data))
    hints = {
        "c3": "Asm::ret",
        "31c0": "Asm::alu(AluOp::xor, Size::b32, Gpr::rax, Gpr::rax)",
        "ba00000000": "Asm::movImm(Size::b32, Gpr::rdx, 0)",
        "480f43c2": "ZObject::cmov(Cond::aboveOrEqual, Gpr::rdx)",
        "480f43c1": "ZObject::cmov(Cond::aboveOrEqual, Gpr::rcx)",
        "480f42c2": "ZObject::cmov(Cond::below, Gpr::rdx)",
    }
    return f"AsmLine(bytes = {raw}, instr = {hints[data]})" if data in hints else f"Frame::line({raw}).get(Triv)"


def instructions(unit):
    lines = ",\n        ".join(instruction(bs) for bs in unit["machine"]["instructions"])
    return f"""    fn code → Code {{ [
        {lines},
    ] }}

    theorem decoded: Code::RightWith([Feature::cmov], code) {{
        Code::encoded([Feature::cmov], code, Refl())
    }}"""


def file(row, changed):
    unit = row["edit"] if changed else row
    data = Path(unit["object"]).read_bytes()
    require(sha256(data) == unit["object_sha256"], "different input object")
    win = row["abi"] == "windows"
    target = "windows" if win else "linux"
    tables = [object_tables.coff_tables(data)] if win else []
    leaf = object_tables.leaf(NAME, unit["machine"]["start"], "code.bytes()", shared_coff=win)
    label = "After" if changed else "Before"
    return "\n\n".join([f"namespace {label} {{", source(unit, changed), instructions(unit), execute(row, unit),
                        bytes_term("object", data), object_tables.directory(target, data), *tables, leaf,
                        """    theorem accepted: Certificate(abi, object, src, paths, shape, first, link, second, code) {
        Certificate::mk(meaning, measured, present, decoded, run)
    }""", "}"])


def part(label, row):
    sections = [f"namespace C::Object::Due::{label} {{", prepare(row), file(row, False)]
    if "edit" in row:
        sections.extend([file(row, True),
                         """    theorem equivalent(space: Store::Space, mem: Store::Pointers::Heap, p: Store::Address,
        out: std::core::result::Result<u64, Fault>, after: Store::Pointers::Heap):
        Before::src.Runs(paths, shape, space, mem, p, out, after)
            ↔ After::src.Runs(paths, shape, space, mem, p, out, after)
    {
        Source::Fields::replacement(Before::src, After::src, paths, shape, Before::parsed, After::parsed,
            space, mem, p, out, after)
    }"""])
    return "\n\n".join([*sections, "}\n"])


def proof(rows):
    return IMPORTS + "\n\n" + "\n".join(part(f"Build{i}", row) for i, row in enumerate(rows))


def prove(folder, rows):
    path = folder / "due.hthr"
    wire = path.with_suffix(".k1")
    proposed = proof(rows)
    path.write_text(proposed)
    heather("fmt", "--write", "--quiet", path, seconds=900)
    checked = check(path, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    for i, row in enumerate(rows):
        row["theorem"] = f"C::Object::Due::Build{i}::Before::accepted"
        if "edit" in row:
            row["edit"]["theorem"] = f"C::Object::Due::Build{i}::After::accepted"
            row["equivalent"] = f"C::Object::Due::Build{i}::equivalent"
    return {**checked, "proposal_sha256": sha256(proposed.encode()), "sha256": sha256(path.read_bytes()),
            "wire_sha256": sha256(wire.read_bytes())}
