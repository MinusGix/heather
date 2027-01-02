"""Generate a certificate tying each named object to both complete files."""

from dataclasses import dataclass, replace

from functools import cached_property

from check import literal
import directory_checks
import directory_proof
from field_checks import refuses
from k1 import require
import lift_code
from record_proof import PREFIX, symbol
import record_access
import record_vector
import record_x86

IMPORTS = """import self::comparison;
import examples::c::record::bridge;
import examples::c::tactic::requests;
import examples::c::writes::reported;
import examples::c::tactic::emit;
import examples::c::tactic::issue;
import std::data::bitvec::resize;
import x86::Base::Address;
import x86::State::Regs;
import x86::Syntax::Instr;
import x86::Syntax::General;
import x86::Syntax::Operand;
import x86::Thread::Asm;
import x86::Thread::Act;
import x86::Thread::Pieces;
import x86::Thread::Ranges;
import x86::Thread::View::{ View };
"""


def imports(samples):
    extra = record_vector.IMPORTS if any(s.vector for s in samples) else ""
    if any(s.readers for s in samples):
        extra += "import examples::c::decode::sse;\n"
    extra += "".join(dict.fromkeys(s.directory.imports for s in samples if s.directory))
    return lift_code.imports([s.row for s in samples]) + "\n" + IMPORTS + extra


def terms(ops):
    return "[\n            " + ",\n            ".join(ops) + "]"


@dataclass
class Sample:
    label: str
    model: str
    row: dict
    data: bytes
    source: str
    ops: list
    order: list
    arguments: list
    paired: bool = True
    namespace: str = PREFIX

    @property
    def original(self):
        return f"Lift::{self.label}::{lift_code.symbol(self.row)}"

    @property
    def abi(self):
        return "Target::" + self.row["abi"]

    @property
    def readers(self):
        return record_x86.has_readers(self.row)

    @cached_property
    def directory(self):
        return directory_proof.for_object(self.row, self.data)

    @property
    def roots(self):
        records = self.namespace + self.model.upper() + "::" + self.label + "::"
        paths = ["requests", "report", "placed" if self.vector else "path"]
        checked = [records + "agrees", records + "fits", *(f"C::Object::Effect::{self.label}::{p}" for p in paths)]
        if self.readers:
            checked.extend("C::Object::" + self.original + "::" + name for name in ["assembled", "decoded"])
            if self.directory:
                checked.append("C::Object::" + self.original + "::checked")
                checked.extend(records + name for name in (["old_with", "new_with", "old_file", "new_file"]
                                                           if self.paired else ["old_with", "old_file"]))
        if self.directory:
            checked.extend("C::Object::Lift::" + self.label + "::" + name for name in ["index", "named"])
        return checked

    @property
    def vector(self):
        return bool(self.row["features"])

    def claim(self, name, body):
        if self.vector:
            return record_vector.issue(self, name, body)
        return f"""    theorem {name}: Path({self.abi}, {self.original}::lines, {body}) {{
        λ own pc v a us => by c_issue(a)
    }}"""

    def extraction(self):
        instructions = record_x86.instructions(self.row, self.ops)
        instructions[self.row["lines"][-1]["offset"]] = "Asm::ret"
        return lift_code.unit(self.label, self.data, [self.row], decode_block=self.readers, directory=self.directory,
                              propose=lambda z: instructions[z["offset"]])

    def execution(self):
        orig = self.original
        return f"""namespace C::Object::Effect::{self.label} {{
    fn body(v: View) → List<Update> {{
        {terms(u.machine() for u in self.ops)}
    }}

{record_vector.checked(self) if self.vector else self.claim("path", "body")}

{record_access.report(self)}

    fn checked(run: Program::Rule({orig}::lines)) → Procedure({self.abi}, Lift::{self.label}::object, {orig}::name, body) {{
        Procedure::mk({orig}::site, {self.row["offset"]}, {orig}::lines, {orig}::features, {orig}::checked, report.execute(run))
    }}
}}"""

    def match(self, title, body):
        rewrite = ", ".join("h." + i * "right." + "left" for i in self.arguments)
        return f"""    theorem {title}(s: Store::Space, map: Object::Transfer::Layout(s), a: Args, v: View,
        h: Call::Input::Arguments(map, interface, a, Object::{self.abi}, v)):
        map.Models({self.source}.actions(a), {body}(v))
    {{
        rw({body}, {rewrite});
        by c_schedule(order(a))
    }}"""

    def connect(self):
        native = f"Object::Effect::{self.label}"
        target = f"Object::{self.abi}"
        obj = f"Object::Lift::{self.label}::object"

        def certify(prog):
            which = "left" if prog == "old" else "right"
            code = "built(run)" if self.source == prog else f"built(run).reuse(λ a => same(a).{which})"
            entry = "Refl()" if self.row["extent"] == "NODUPLICATES contribution" else "⟨Refl(), Refl()⟩"
            # Clients project the concrete interface and code location.
            ty = f'Call::Verified({target}, {prog.title()}::Expanded::file, {obj}, {symbol(self.row["name"])})'
            return f"""    fn {prog}_with(run: Program::Rule(Object::{self.original}::lines)) →
        {ty}
    {{
        Call::Verified::mk(decls, interface, declared, Refl(), {prog}, {code}, {entry})
    }}

    fn {prog}_file → {ty} {{
        {prog}_with(Program::rule(Object::{self.original}::lines))
    }}"""

        proofs = "\n\n".join(certify(p) for p in (("old", "new") if self.paired else ("old",)))
        return f"""namespace {self.namespace}{self.model.upper()}::{self.label} {{
    fn observed → Object::Straight::Observations(Object::{self.original}::lines) {{
        Object::Straight::Observations::mk({native}::events, {native}::requests)
    }}

    fn order(a: Args) → Actions {{
        {terms(self.order)}
    }}

    theorem fits: interface.params.len() <= Call::limit({target}) {{ by decide }}

{self.match("agrees", native + "::body")}

    fn built(run: Program::Rule(Object::{self.original}::lines)) →
        Call::Machine({target}, {obj}, interface, {self.source}.actions) {{
        Call::Machine::mk(fits, {native}::body, {native}::checked(run), agrees)
    }}

{proofs}
}}"""

    def negative(self):
        # Change the first displacement in the proposed update list.
        # Keep the source order, bytes and decoded instructions intact.
        wrong = [replace(self.ops[0], at=self.ops[0].at + 1), *self.ops[1:]]
        bad = f"Object::Effect::{self.label}::displaced"
        orig = self.original
        start, n = self.row["offset"], self.row["length"]
        data = bytearray(self.data[start:start+n])
        data[-1] ^= 1
        goals = [f"{key}_{self.label}" for key in ("wrong_bytes", "wrong_path", "wrong_order")]
        return f"""namespace C::Object::Effect::{self.label} {{
    fn displaced(v: View) → List<Update> {{
        {terms(u.machine() for u in wrong)}
    }}

    theorem {goals[0]}: Lift::{self.label}::object.slice({start}, {orig}::bytes.len()) = Some({literal(data)}) {{
        rw({orig}::contents);
        Refl()
    }}

{self.claim(goals[1], "displaced")}
}}
namespace {self.namespace}{self.model.upper()}::{self.label} {{
{self.match(goals[2], bad)}
}}""", goals


def sample(i, path, header, models, source, *, paired=True, namespace=PREFIX):
    row, data = record_x86.function(path, header)
    model = "lp64" if row["abi"] == "sysv" else "llp64"
    require(model in models, f"{path} needs --model {model} or both")
    return Sample(f"Object{i}", model, row, data, source, *record_x86.proposal(row, models[model]),
                  paired=paired, namespace=namespace)


def proof(samples):
    parts = [imports(samples)]
    roots = ["C::Source::Records::Call::Verified::source"]
    if any(s.paired for s in samples):
        roots.insert(0, "C::Source::Records::Call::Machine::reuse")
    if any(s.readers and s.directory for s in samples):
        roots.extend(["Program::rule", "C::Source::Records::Call::Verified::returns"])
    for s in samples:
        parts.extend([s.extraction(), s.execution(), s.connect()])
        roots.extend(s.roots)
    return "\n\n".join(parts) + "\n", roots


def controls(out, samples):
    parts = ["import self::objects;", imports(samples)]
    goals = []
    for s in samples:
        text, names = s.negative()
        parts.append(text)
        goals.extend(names)
    errors = refuses(out / "wrong_objects.hthr", "\n\n".join(parts) + "\n", goals, "c_schedule")
    for i in range(0, len(errors), 3):
        contents, path, order = errors[i:i+3]
        expected = "expected two adjacent eight-byte stores" if samples[i // 3].vector else "type mismatch"
        require("proves an equality only when" in contents and expected in path
                and "different field displacement" in order, errors[i:i+3])
    print("  rejected", len(goals), "incorrect object, path and source claims", flush=True)
    goals.extend(record_access.controls(out, samples, imports(samples)))
    return goals + directory_checks.controls(out, samples, imports(samples))
