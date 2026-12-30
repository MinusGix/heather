"""Generate declarations proving each candidate in flags.py."""

from copy import deepcopy
from pathlib import Path

from check import bytes_term, literal
from field_checks import refuses
import footprint
from k1 import check, heather, require
import object_tables
from read import sha256, source_text

IMPORTS = footprint.IMPORTS.replace("examples::c::frame::machine", "examples::c::flags::file") + """
import examples::c::field::code;
import x86::Thread::Act;
import x86::Thread::Asm;
import x86::Syntax::Operand;
"""


def fragments(unit, info):
    data = Path(unit["expansion"]).read_bytes()
    require(sha256(data) == unit["input_sha256"], "changed expansion")
    fields = {k: data[slice(*v)] for k, v in info["spans"].items()}
    require({k: sha256(v) for k, v in fields.items()} == info["sha256"], "wrong C intervals")
    return "\n\n".join(source_text(k, v) for k, v in fields.items())


def selection(unit, f):
    preamble = fragments(unit, f)
    masks = f["masks"]
    values = f["measurements"]["values"]
    size, align, offset, width, alignment = values[:5]
    load = f["machine"]["read"]
    delta = load["offset"] - offset
    access = "Access::full" if load["size"] == 4 else f"Access::byte({delta})"
    if len(masks) == 1:
        test = f'any({masks[0]})'
        expression = f'(x >> {f["machine"]["shift"]}) & 1'
    else:
        a, b = masks
        test = f'unless({a}, {b})'
        expression = f"if (x & bv({a | b}, 32)) == bv({a}, 32) {{ 1 }} else {{ 0 }}"
    return f"""{preamble}

    fn src → Source::Flag::Input {{
        Source::Flag::Input::mk(Expanded::decl, Expanded::member, Expanded::constants, Expanded::body)
    }}

    fn definition → Source::Flag::Definition {{
        Source::Flag::Definition::mk(b"{f['id']}", b"{f['type']}", b"{f['field']}", Source::Flag::Test::{test})
    }}

    theorem parsed: Source::Flag::read(src) = Some(definition) {{ Refl() }}

    fn observation → List<ℕ> {{ {values} }}

    fn selection → Member {{
        Field::Selection::mk({size}, {align}, {offset}, {width}, {alignment},
            by omega, by omega, {{ have h: 4 <= {width} := by omega; h }})
    }}

    theorem measured: selection.matches(observation) = true {{ Refl() }}

    fn access → Access {{ {access} }}
    fn op(x: u32) → u32 {{ {expression} }}

    theorem computes: (x: u32) → op(access.from_word(x)) = definition.test.result(x) {{
        λ x => by bv_decide
    }}"""


def machine(unit, f):
    row = f["machine"]
    lines = ["Frame::line(" + literal(bytes.fromhex(bs)) + ").get(Triv)" for bs in row["instructions"]]
    extra = "()" if unit["abi"] == "sysv" else "⟨Refl(), Refl()⟩"
    if row["read"]:
        field = row["read"]
        n, size, reg = field["offset"], field["size"], field["register"]
        require(reg == ("rdi" if unit["abi"] == "sysv" else "rcx"), "unexpected base register")
        # Use one spelling for the symbolic memory operand on both sides
        # of the bit-vector equality. The byte and decoder checks below
        # require the canonical load to be the actual first instruction.
        kind = "dword" if size == 4 else "uchar"
        lines[0] = f"Field::code(Field::Op::{kind}, abi, {n}).get(0).get(Triv)"
        base = "match abi { sysv => Gpr::rdi, windows => Gpr::rcx }"
        at = f"Act::moved(v.gpr.{reg}, Asm::after({base}, {n}).disp)"
        load = f"v.mem.word({8 * size}, {size}, {at})"
        if size == 1:
            load = f"Bits::zext(32, {load})"
        effect = f"op({load})"
        arg = " field"
        access = "own.Reads(access.place(abi.pointer(v), selection.offset)) →"
        term = "op(access.load(v.mem, abi.pointer(v), selection.offset))"
        grant = f"Rights::reading(v.gpr.{reg} + bv({n}, 64), {size}, field),\n                    "
    else:
        effect = term = str(f["constant"])
        arg = access = grant = ""
    instructions = ",\n        ".join(lines)
    finish = f"""(Rights::reading(v.gpr.rsp, 8, g.readable),
                    (g.lands, Returned::mk(Frame::Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
                        Refl(), Refl(), {extra}), by bv_decide)))"""
    if grant:
        finish = f"({grant}{finish})"
    return f"""    fn code → Code {{ [
        {instructions},
    ] }}

{object_tables.leaf(f['id'], row["start"], "code.bytes()", shared_coff=unit["abi"] == "windows")}

    theorem decoded: Code::RightWith([], code) {{
        Code::right_with([], code, Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))
    }}

    theorem run: (own: Rights) → (v: View) → Program(own, v.rip, code) → Called(own, v) →
        {access} Eventually(own, Returned(abi, v, {term}), v)
    {{
        λ own v pg g{arg} => Program::run(own := own, base := v.rip, lines := code, pg, [],
            Returned(abi, v, {effect}), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                {finish})
    }}"""


def function(unit, f, i):
    if "constant" in f:
        source = fragments(unit, f)
        claim = f"""    theorem accepted: Constant(abi, object, b"{f['id']}", Expanded::decl, Expanded::body, {f['constant']}, code) {{
        Constant::mk(Refl(), present, decoded, run)
    }}"""
    else:
        source = selection(unit, f)
        claim = """    theorem accepted: Certificate(abi, object, src, definition, selection, observation, access, op, code) {
        Certificate::mk(parsed, measured, le_of_leb(Refl()), computes, present, decoded, run)
    }"""
    f["theorem"] = f"Unit{unit['entry']}::Entry{i}::accepted"
    return "\n\n".join([f"namespace Entry{i} {{", source, machine(unit, f), claim, "}"])


def part(unit):
    data = Path(unit["object"]).read_bytes()
    require(sha256(data) == unit["object_sha256"], "object changed before proof")
    abi = unit["abi"]
    target = "linux" if abi == "sysv" else "windows"
    tables = [object_tables.coff_tables(data)] if abi == "windows" else []
    return "\n\n".join([f"namespace C::Object::Flag::Unit{unit['entry']} {{",
                        f"    fn abi → Target {{ Target::{abi} }}", bytes_term("object", data),
                        object_tables.directory(target, data), *tables,
                        *(function(unit, f, i) for i, f in enumerate(unit["functions"])), "}\n"])


def controls(folder, units):
    unit, row = next(((u, f) for u in units for f in u["functions"] if len(f.get("masks", [])) == 1),
                     (None, None))
    require(row, "controls need one test of a single mask")
    folder.mkdir()

    def claim(f):
        return IMPORTS + "\nnamespace C::Object::Flag::Control {\n" + selection(unit, f) + "\n}\n"

    mask = deepcopy(row)
    mask["masks"][0] ^= 1
    refuses(folder / "constant.hthr", claim(mask).split("    fn observation")[0] + "}\n", "parsed")
    shape = deepcopy(row)
    shape["measurements"]["values"][5] = 1
    refuses(folder / "type.hthr", claim(shape).split("    fn access")[0] + "}\n", "measured")
    shifted = deepcopy(row)
    shifted["machine"]["shift"] ^= 1
    refuses(folder / "shift.hthr", claim(shifted), "computes", marker="bv_decide")
    print(row["id"], "refused a changed mask, a signed field and a wrong shift")


def prove(out, units, negative=False):
    path = out / "flags.hthr"
    wire = path.with_suffix(".k1")
    path.write_text(IMPORTS + "\n\n" + "\n\n".join(part(u) for u in units))
    heather("fmt", "--write", "--quiet", path, seconds=600)
    report = check(path, wire=wire, seconds=2400, arena_fuel=3_000_000_000)
    if negative:
        controls(out / "controls", units)
    return {**report, "sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
