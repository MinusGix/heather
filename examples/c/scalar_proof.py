"""Generate source, decoder and symbolic execution obligations for scalar.py."""

from pathlib import Path

from check import bytes_term, literal
import footprint
from k1 import check, heather, require
import object_tables
from read import sha256, source_text

IMPORTS = footprint.IMPORTS.replace("examples::c::frame::machine", "examples::c::scalar::refine") + """
import std::tactic::bv_decide;
import x86::Thread::Act;
"""


def domain(f):
    if "witnesses" in f:
        words = ", ".join(str(n) for n in f["witnesses"])
        return f"""    theorem partial: Partial(input, definition, {words}) {{
        Partial::mk(parsed, Refl(), Refl())
    }}"""
    return """    theorem defined(x, y: u32): definition.evaluate(input.mode, x, y).defined = true { by bv_decide }

    theorem total: Total(input, definition) { Total::mk(parsed, defined) }"""


def theorem(unit, i):
    return f"Unit{unit['entry']}::Entry{i}::accepted"


def preamble(unit, f, i):
    data = Path(unit["expansion"]).read_bytes()
    require(sha256(data) == unit["input_sha256"], "changed scalar input")
    fields = {key: data[slice(*span)] for key, span in f["spans"].items()}
    require({k: sha256(v) for k, v in fields.items()} == f["sha256"], "changed scalar intervals")
    source = "\n\n".join(source_text(k, v) for k, v in fields.items())
    aliases = ", ".join("Expanded::" + k for k in fields if k != "body")
    plan = f["machine"]
    abi = unit["abi"]
    code = ",\n        ".join("Frame::line(" + literal(bytes.fromhex(b)) + ").get(Triv)" for b in plan["lines"])
    features = "[Feature::cmov]" if plan["cmov"] else "[]"
    decoder = ("Code::encoded(features, code, Refl())" if plan["cmov"] else
               "Code::right_with([], code, Code::decoded(code, Refl(), λ _ _ => Refl(), λ _ _ => Refl()))")
    f["theorem"] = theorem(unit, i)
    return f"""namespace Entry{i} {{
{source}

    fn input → Input {{
        Input::mk(Source::Scalar::Overflow::{unit["mode"]}, [{aliases}], Expanded::body)
    }}

    fn definition → Source::Scalar::Definition {{ {f["ast"]} }}

    theorem parsed: input.parse() = Some(definition) {{ Refl() }}

{domain(f)}

    fn code → Code {{ [
        {code},
    ] }}

{object_tables.leaf(f["id"], plan["start"], "code.bytes()", shared_coff=abi == "windows")}

    fn features → List<Feature> {{ {features} }}

    theorem decoded: Code::RightWith(features, code) {{
        {decoder}
    }}"""


def function(unit, f, i):
    extra = "()" if unit["abi"] == "sysv" else "⟨Refl(), Refl()⟩"
    return f"""{preamble(unit, f, i)}

    fn value(v: View) → Source::Scalar::Value {{ definition.evaluate(input.mode, first(abi, v), second(abi, v)) }}

    theorem run: (own: Rights) → (v: View) → Program(own, v.rip, code) → Called(own, v) →
        Eventually(own, Returned(abi, v, value(v)), v)
    {{
        λ own v pg g => Program::run(own := own, base := v.rip, lines := code, pg, [],
            Returned(abi, v, value(v)), 0, v, Linear::plus_zero(v.rip).symm, λ us =>
                (Rights::reading(v.gpr.rsp, 8, g.readable),
                    (g.lands, Returned::mk(Frame::Returned::mk(HasReturned::mk(Refl(), Refl(), Refl(), Refl(), g.up),
                        Refl(), Refl(), {extra}), λ safe => by bv_decide))))
    }}

    theorem accepted: Certificate(abi, object, input, definition, features, code) {{
        Certificate::mk(parsed, present, decoded, run)
    }}
}}"""


def part(unit, emit=function):
    data = Path(unit["object"]).read_bytes()
    require(sha256(data) == unit["object_sha256"], "object changed before scalar proof")
    abi = unit["abi"]
    target = "linux" if abi == "sysv" else "windows"
    tables = [object_tables.coff_tables(data)] if abi == "windows" else []
    return "\n\n".join([f"namespace C::Object::Scalar::Unit{unit['entry']} {{",
                        f"    fn abi → Target {{ Target::{abi} }}", bytes_term("object", data),
                        object_tables.directory(target, data), *tables,
                        *(emit(unit, f, i) for i, f in enumerate(unit["functions"])), "}\n"])


def comparison(i, old, new, condition=None):
    a, b = (r["theorem"].removesuffix("::accepted") for r in (old, new))
    if condition:
        return condition.objects(i, a, b)
    module = b.split("::")[0]
    return f"""namespace C::Object::Scalar::Change{i} {{
    theorem included: Refines({a}::input, {a}::definition, {b}::input, {b}::definition) {{
        Refines::mk({a}::parsed, {b}::parsed, Refl(), Refl(),
            λ x y => Preserves::mk(λ h => by bv_decide, λ h => by bv_decide))
    }}

    theorem supplies: Certificate({module}::abi, {module}::object,
        {a}::input, {a}::definition, {b}::features, {b}::code) {{
        included.replace({b}::accepted)
    }}
}}"""


def proposal(units, pairs=(), *, condition=None):
    blocks = [IMPORTS, *map(part, units)]
    if condition:
        blocks.insert(0, "import examples::c::scalar::conditional;")
        blocks.append("namespace C::Object::Scalar {\n" + condition.definitions() + "\n}")
    blocks.extend(comparison(i, l, r, condition) for i, (l, r) in enumerate(pairs))
    return "\n\n".join(blocks)


def prove(out, units, pairs=(), *, condition=None):
    text = proposal(units, pairs, condition=condition)
    src = out / "proof.hthr"
    wire = src.with_suffix(".k1")
    src.write_text(text)
    heather("fmt", "--write", "--quiet", src, seconds=600)
    receipt = check(src, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    receipt.update(certificate_sha256=sha256(src.read_bytes()), wire_sha256=sha256(wire.read_bytes()))
    return receipt
