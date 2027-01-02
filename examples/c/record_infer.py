"""Propose a named field contract. Heather must prove the proposal from the file.

The proposal carries C names and values, never offsets or an instruction
schedule. The proof checks it independently of the Python parser and Clang.
"""

from dataclasses import dataclass

from field_checks import refuses
from k1 import require
from record_client import image, scope
from record_proof import PREFIX, fields, selector, spelling, symbol, width


def pointer_tag(ty):
    kind, tag = ty
    if kind == "opaque":
        return 'b"void"'
    if kind == "callback":
        return 'b"void(void)"'
    require(kind == "pointer", "expected a pointer field")
    return symbol(tag)


def reading(ty, n, rhs, info):
    """Translate a proposed assignment into a typed value at return."""
    kind, tag = ty
    if kind == "unsigned":
        x = "0" if rhs == "0" else f"a.words({symbol(rhs)}).resize({8 * n})"
        return f"Init::Input::unsigned({n}, {x})"
    if kind == "enumeration":
        constants = dict(info["enums"][tag])
        x = str(constants[rhs]) if rhs in constants else f"a.words({symbol(rhs)}).resize(32)"
        return f"Init::Input::tag({symbol(tag)}, {x})"
    if rhs == "0":
        x = "None"
    elif kind == "pointer":
        x = f"Some(a.base({symbol(rhs)}))"
    else:
        x = f"a.pointer({symbol(rhs)})"
    return f"Init::Input::pointer({pointer_tag(ty)}, {x})"


@dataclass(frozen=True)
class Entry:
    path: tuple[str, ...]
    ty: tuple[str, str]
    change: str
    rhs: str
    width: int
    initial: str | None

    def term(self):
        return f"({selector(self.path)}, Named::Change::{self.change})"

    def alternative(self):
        """One different value of exactly the right C type, or the opposite update."""
        kind, tag = self.ty
        if self.initial:
            flipped = str(self.rhs != "++").lower()
            return "", f"adjust({self.width}, {flipped}, {self.initial})"
        if kind == "unsigned":
            return f", other: BitVec({8 * self.width})", f"set(Init::Input::unsigned({self.width}, other))"
        if kind == "enumeration":
            return ", other: BitVec(32)", f"set(Init::Input::tag({symbol(tag)}, other))"
        return ", other: Store::Pointer", f"set(Init::Input::pointer({pointer_tag(self.ty)}, other))"

    def show(self):
        field = spelling(self.path)
        if self.initial:
            op = "+" if self.rhs == "++" else "-"
            return f"{field} = old({field}) {op} 1 (mod 2^{8 * self.width})"
        return f"{field} = {self.rhs} ({self.width} bytes)"

    def report(self):
        return dict(field=spelling(self.path), type=self.ty, value=self.rhs, bytes=self.width, initial=self.initial)


@dataclass(frozen=True)
class Proposal:
    model: str
    root: str
    entries: tuple[Entry, ...]

    @property
    def bind(self):
        previous = [f"{e.initial}: BitVec({8 * e.width})" for e in self.entries if e.initial]
        return ", ".join(["a: Args", *previous])

    @property
    def args(self):
        return ", ".join(["a", *(e.initial for e in self.entries if e.initial)])

    def source(self, paired):
        facts = ",\n            ".join(e.term() for e in self.entries)
        root = symbol(self.root)
        loaded = "loads(a).left" if paired else "loads(a)"
        text = f"""namespace {PREFIX}{self.model.upper()}::Inferred {{
    fn fields({self.bind}) → Named::Fields {{
        [
            {facts}
        ]
    }}

    theorem original({self.bind}):
        Named::Certified(model, Old::Expanded::file, a, {root}, fields({self.args}))
    {{
        by c_named(old.signature_of(declared), {loaded})
    }}"""
        if paired:
            text += f"""

    theorem edited({self.bind}):
        Named::Certified(model, New::Expanded::file, a, {root}, fields({self.args}))
    {{
        revision.certified(original({self.args}))
    }}"""
        goals = []
        for version, cert in versions(paired):
            src = f"{version.title()}::Expanded::file"
            text += f"""

    theorem {version}_result({self.bind}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable(model, {src}, a, s, {root}),
        init: Named::Initial(model, {src}, a, m, fields({self.args}))):
        Named::Done(model, {src}, a, s, m, fields({self.args}))
    {{
        {cert}({self.args}).execute(live, init)
    }}"""
            goals.extend([cert, version + "_result"])
        return text + "\n}", [PREFIX + self.model.upper() + "::Inferred::" + g for g in goals]

    def calls(self, sample):
        text = f"""namespace {scope(sample)}::InferredCall {{
    fn selected → Call::Image {{ {image(sample)} }}"""
        goals = []
        for version, cert in versions(sample.paired):
            target = f"Object::{sample.abi}"
            text += f"""

    theorem {version}_call({self.bind}, v: View):
        Named::Dispatch({target}, {version.title()}::Expanded::file, selected, {version}_file.machine.code.lines,
            a, {symbol(self.root)}, Inferred::fields({self.args}), v, observed.events(v))
    {{
        by c_dispatch({version}_file, Inferred::{cert}({self.args}), observed.requests(v))
    }}"""
            goals.append(scope(sample) + "::InferredCall::" + version + "_call")
        return text + "\n}", goals


def versions(paired):
    yield "old", "original"
    if paired:
        yield "new", "edited"


def propose(source, model, info):
    effects = source.effects
    require(len({e.path[0] for e in effects}) == 1, "contract inference needs one destination record")
    require(len(set(source.paths)) == len(effects), "contract inference needs distinct destination fields")
    root = effects[0].path[0]
    params = dict(info["params"])
    require(root in params, f"unknown record parameter {root}")
    kind, tag = params[root]
    require(kind == "pointer", f"{root} is not a record pointer")
    types = {route: ty for route, _, ty in fields(info["records"], tag)}
    entries = []
    for i, e in enumerate(effects):
        require(e.path[1:] in types, f"unknown field {spelling(e.path)}")
        ty = types[e.path[1:]]
        n = width(ty, model)
        initial = None
        if e.rhs in ("++", "--"):
            initial = f"prior{i}"
            change = f"adjust({n}, {str(e.rhs == '++').lower()}, {initial})"
        else:
            change = f"set({reading(ty, n, e.rhs, info)})"
        entries.append(Entry(e.path, ty, change, e.rhs, n, initial))
    return Proposal(model, root, tuple(entries))


def proof(proposals, paired, samples):
    """Each model gets a readable source contract. Reuse it for every object."""
    sources = ["""import self::comparison;
import examples::c::record::transfer;
import examples::c::tactic::named;
import std::core::option;
import std::data::bitvec::resize;
import std::data::list::list;"""]
    roots, summary = [], {}
    for key, p in proposals.items():
        source, names = p.source(paired)
        sources.append(source)
        roots.extend(names)
        summary[key] = dict(root=p.root, fields=[e.report() for e in p.entries], roots=names, calls={})
    modules = {"contracts.hthr": "\n\n".join(sources) + "\n"}
    if samples:
        proofs = ["""export import self::contracts;
import self::objects;
import self::comparison;
import examples::c::tactic::dispatch;
import x86::Thread::View::{ View };"""]
        for s in samples:
            calls, names = proposals[s.model].calls(s)
            proofs.append(calls)
            both = bool(s.readers and s.directory)
            summary[s.model]["calls"][s.label] = dict(theorems=names, both=both)
            if both:
                roots.extend(names)
        modules["inferred.hthr"] = "\n\n".join(proofs) + "\n"
    return modules, roots, summary

def controls(out, proposals, paired):
    bad = ["""import self::comparison;
import examples::c::tactic::named;
import std::core::option;
import std::data::bitvec::resize;
import std::data::list::list;"""]
    goals = []
    loaded = "loads(a).left" if paired else "loads(a)"
    for key, p in proposals.items():
        bad.append(f"namespace {PREFIX}{key.upper()}::TestProposals {{")
        terms = [e.term() for e in p.entries]
        for i, entry in enumerate(p.entries):
            binder, change = entry.alternative()
            wrong = f"({selector(entry.path)}, Named::Change::{change})"
            for label, args, item in (("drop", "", []), ("alter", binder, [wrong])):
                name = f"{label}_{key}_{i}"
                goals.append(name)
                fields = ",\n            ".join(terms[:i] + item + terms[i+1:])
                bad.append(f"""    theorem {name}({p.bind}{args}):
        Named::Certified(model, Old::Expanded::file, a, {symbol(p.root)}, [
            {fields}
        ])
    {{
        by c_named(old.signature_of(declared), {loaded})
    }}""")
        bad.append("}")
    errors = refuses(out / "wrong_contracts.hthr", "\n\n".join(bad) + "\n", goals, marker="c_named")
    for name, error in zip(goals, errors, strict=True):
        require("there is no instance" in error or "cannot reorder the claimed effects" in error, (name, error))
    print(f"  rejected {len(goals)} missing or changed contract fields", flush=True)
    return goals
