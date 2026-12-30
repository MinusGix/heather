"""Generate a single theorem for a parsed struct constructor and its relocatable code."""

from pathlib import Path

from check import bytes_term, literal
from field_checks import refuses
from k1 import check, heather, require
import object_tables
from read import sha256, source_text

IMPORTS = """import examples::c::aggregate::file;
import examples::c::object::directory;
import std::core::option;
import std::data::bytes;
import std::data::list::list;
import std::data::list::window;
import x86::Thread::Decoded;
import x86::Thread::Fetch;
import x86::Thread::Pieces;
import x86::Thread::Ranges;
import x86::State::Regs;
import x86::Thread::View::{ View };
import x86::Thread::Steps::{ Eventually };
"""


def inputs(out, row):
    result = {}
    for key, info in row["proof_inputs"].items():
        data = (out / row["tag"] / (key + ".i")).read_bytes()
        require(sha256(data) == info["sha256"], "source interval changed")
        result[key] = data
    return result


def source(row, parts):
    windows = row["profile"] == "mingw"
    target = "windows" if windows else "sysv"
    kind = "Hidden" if windows else "RegisterPair"
    terms = "\n\n".join(source_text(key, data) for key, data in parts.items())
    values = ", ".join(map(str, row["probe"]["values"]))
    return f"""namespace C::Object::Aggregate::{row["tag"]} {{
    fn abi → Target {{ Target::{target} }}

{terms}

    fn src → Source::Aggregate::File {{
        Source::Aggregate::File::mk(Expanded::alias, Expanded::record, Expanded::definition)
    }}

    fn body → Source::Aggregate::Function {{ Source::Aggregate::read(model(abi), src).get(Triv) }}

    theorem parsed: Source::Aggregate::read(model(abi), src) = Some(body) {{ Refl() }}

    theorem copies: (p: Store::Pointer) → (n: u32) →
        Source::Aggregate::evaluate(body, p, n) = Some(Source::Aggregate::Value::mk(p, n))
    {{
        λ p n => Refl()
    }}

    theorem constructor: Source::Aggregate::Constructor(model(abi), src, b"uv_buf_init", body.fields) {{
        Source::Aggregate::Constructor::mk(body, parsed, Refl(), Refl(), copies)
    }}

    theorem convention: lower(abi, body.fields) {{
        Source::Aggregate::{kind}::mk(Refl(), Refl(), Refl())
    }}

    theorem observed: Source::Aggregate::measurements(model(abi), body.fields) = Some([{values}]) {{
        Refl()
    }}"""


def run(order):
    back = "HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.call.up)"
    post = f"InRegisters::mk(Frame::Returned::mk({back}, Refl(), Refl(), ()), Refl(), Refl())"
    done, lands = "", "g.call.lands"
    uses = []
    if order is not None:
        require(order in ("length_first", "base_first"), order)
        done = f"have stored := {order}(v, g.apart);\n            "
        lands = "stored.lands(g.call.lands)"
        back = "HasReturned::mk(stored.back, Refl(), Refl(), Refl(), g.call.up)"
        post = f"InMemory::mk({back}, Refl(), ⟨Refl(), Refl()⟩, Refl(), stored)"
        uses = ["Rights::writing(v.gpr.rcx, 4, g.len)",
                "Rights::writing(base_at(v.gpr.rcx).start, 8, g.ptr)"]
        if order == "base_first":
            uses.reverse()
    uses.append("Rights::reading(v.gpr.rsp, 8, g.call.readable)")
    term = f"({lands}, {post})"
    for need in reversed(uses):
        term = f"({need},\n                {term})"
    return f"""    theorem returns: (own: Rights) → (v: View) → Program(own, v.rip, code) →
        Ready(abi, own, v) → Eventually(own, ResultAt(abi, v), v)
    {{
        λ own v pg g => {{
            {done}Program::run(own := own, base := v.rip, lines := code, pg,
                [], ResultAt(abi, v), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                {term})
        }}
    }}"""


def part(out, row):
    obj = Path(row["object"]).read_bytes()
    require(sha256(obj) == row["object_sha256"], "changed object")
    target = "linux" if row["profile"] == "linux" else "windows"
    info = row["code"]
    lines = ",\n        ".join("Frame::line(" + literal(bytes.fromhex(x)) + ").get(Triv)" for x in info["lines"])
    leaf = object_tables.leaf("uv_buf_init", info["start"], "code.bytes()", split_coff=obj if target == "windows" else None)
    return f"""{source(row, inputs(out, row))}

    fn code → Code {{ [
        {lines},
    ] }}

    theorem decoded: Code::RightWith([], code) {{
        Code::right_with([], code, Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))
    }}

{run(info["order"])}

{bytes_term("object", obj)}

{object_tables.directory(target, obj)}

{leaf}

    theorem checked: Certificate(abi, src, object, b"uv_buf_init", code) {{
        Certificate::mk(body.fields, constructor, convention, present, decoded, returns)
    }}
}}"""


def controls(out, row):
    parts = inputs(out, row)
    for key, before, after, goal, marker in (
        ("count", b"buf.len = len;", b"buf.len = 0;", "copies", "Refl()"),
        ("base", b"buf.base = base;", b"buf.base = 0;", "copies", "Refl()"),
    ):
        definition = parts["definition"]
        require(definition.count(before) == 1, "unexpected spelling")
        altered = {**parts, "definition": definition.replace(before, after)}
        text = IMPORTS + "\n" + source(row, altered) + "\n}\n"
        refuses(out / (row["tag"] + "_" + key + ".hthr"), text, goal, marker=marker)
    # Keep the size and alignment but exchange the member declarations.
    record = parts["record"].splitlines(keepends=True)
    require(len(record) == 4, "unexpected member declaration lines")
    record[1], record[2] = record[2], record[1]
    altered = {**parts, "record": b"".join(record)}
    text = IMPORTS + "\n" + source(row, altered).split("    theorem observed:")[0] + "}\n"
    refuses(out / (row["tag"] + "_order.hthr"), text, "convention", marker="Refl()")
    print(row["tag"], "refused zero length, null result field and exchanged member order", flush=True)


def prove(out, rows, negative=False):
    reports = {}
    for profile in dict.fromkeys(r["profile"] for r in rows):
        group = [r for r in rows if r["profile"] == profile]
        path = out / (profile + ".hthr")
        wire = path.with_suffix(".k1")
        path.write_text(IMPORTS + "\n" + "\n\n".join(part(out, r) for r in group) + "\n")
        heather("fmt", "--write", "--quiet", path, seconds=600)
        report = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
        reports[profile] = {**report, "sha256": sha256(path.read_bytes()), "wire_sha256": sha256(wire.read_bytes())}
        if negative:
            controls(out, group[0])
    return reports
