"""Propose a chain of two named C contracts for Heather to check."""

from dataclasses import dataclass
from itertools import product

from k1 import require
from record_infer import Proposal, reading
from record_proof import PREFIX, selector, spelling, symbol

SOURCE = """import self::first::comparison;
import self::second::comparison;
import self::first::contracts;
import self::second::contracts;
import examples::c::tactic::chain;
import std::core::option;
import std::data::bitvec::resize;
import std::data::list::list;"""

MACHINE = """import self::first::objects;
import self::second::objects;
import self::first::inferred;
import self::second::inferred;
import examples::c::record::handoff;"""


def word(e):
    """Raw unsigned result of the first call, for a subsequent read."""
    require(e.ty[0] == "unsigned", f"{spelling(e.path)} is not an unsigned counter")
    if e.initial:
        return f"Store::Writes::change({e.initial}, {str(e.rhs == '++').lower()})"
    if e.rhs == "0":
        return "0"
    return f"a.words({symbol(e.rhs)}).resize({8 * e.width})"


def value(e, info):
    if e.initial:
        return f"Init::Input::unsigned({e.width}, {word(e)})"
    return reading(e.ty, e.width, e.rhs, info)


@dataclass(frozen=True)
class Plan:
    model: str
    first: Proposal
    second: Proposal
    info: dict

    def __post_init__(self):
        for e in self.second.entries:
            if e.initial:
                self.prior(e)

    def prior(self, e):
        previous = next((p for p in self.first.entries if p.path[1:] == e.path[1:]), None)
        require(previous and previous.ty == e.ty and previous.width == e.width,
                f"the first call must supply the counter {spelling(e.path)}")
        return previous

    @property
    def kept(self):
        written = {e.path[1:] for e in self.second.entries}
        return [(e, (self.second.root, *e.path[1:])) for e in self.first.entries if e.path[1:] not in written]

    @property
    def bind(self):
        return self.first.bind + ", b: Args"

    @property
    def use(self):
        return self.first.args + ", b"

    @property
    def right(self):
        return ", ".join(["b", *(word(self.prior(e)) for e in self.second.entries if e.initial)])

    @property
    def same(self):
        return f"a.base({symbol(self.first.root)}) = b.base({symbol(self.second.root)})"

    @property
    def name(self):
        return PREFIX + "Chain::" + self.model.upper()

    def source(self):
        m = self.model.upper()
        f, g = f"First::{m}", f"Second::{m}"
        p, q = symbol(self.first.root), symbol(self.second.root)
        left, right = self.first.args, self.right
        saved = ",\n            ".join(f"({selector(route)}, {value(e, self.info)})" for e, route in self.kept)
        return f"""namespace {self.name} {{
    fn first({self.first.bind}) → Named::Invocation {{
        Named::Invocation::mk(First::Old::Expanded::file, a, {p}, {f}::Inferred::fields({left}))
    }}

    fn second({self.bind}) → Named::Invocation {{
        Named::Invocation::mk(Second::Old::Expanded::file, b, {q}, {g}::Inferred::fields({right}))
    }}

    fn saved({self.first.bind}) → Questions {{
        [{saved}]
    }}

    theorem share(a, b: Args, same: {self.same}):
        Named::Shared({f}::model, First::Old::Expanded::file, a, {p}, Second::Old::Expanded::file, b, {q})
    {{
        by c_share({f}::old, {f}::declared, {g}::old, {g}::declared, same)
    }}

    theorem chain({self.bind}, same: {self.same}):
        Named::Chain({f}::model, first({left}), second({self.use}), saved({left}))
    {{
        by c_chain(share(a, b, same), {f}::old.signature_of({f}::declared), {g}::old.signature_of({g}::declared))
    }}

    theorem execute({self.bind}, same: {self.same}, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable({f}::model, First::Old::Expanded::file, a, s, {p}),
        init: Named::Initial({f}::model, First::Old::Expanded::file, a, m, {f}::Inferred::fields({left}))):
        Named::Outcome({f}::model, first({left}), second({self.use}), saved({left}), s, m)
    {{
        chain({self.use}, same).execute({f}::Inferred::original({left}), {g}::Inferred::original({right}), live, init)
    }}"""

    def binary(self, sample, first):
        prefix = ("First" if first else "Second") + "::" + self.model.upper() + "::" + sample.label
        code = f"bin{sample.label}"
        task = f"first({self.first.args})" if first else f"second({self.use})"
        name = "run" + sample.label
        use = self.first.args if first else self.right
        return f"""    fn {code} → Named::Binary {{
        Named::Binary::mk({prefix}::InferredCall::selected, {prefix}::old_file.machine.code.lines,
            {prefix}::observed.events)
    }}

    theorem {name}({self.first.bind if first else self.bind}):
        Named::Runs(Object::{sample.abi}, {task}, {code})
    {{
        {prefix}::InferredCall::old_call({use})
    }}""", name

    def pair(self, one, two):
        require(one.abi == two.abi and one.model == two.model == self.model, "different calling conventions")
        left, right = one.label, two.label
        name = left + "_then_" + right
        target = "Object::" + one.abi
        return f"""    theorem {name}({self.bind}, same: {self.same}):
        Named::Together({target}, first({self.first.args}), second({self.use}),
            bin{left}, bin{right}, saved({self.first.args}))
    {{
        chain({self.use}, same).join(t := {target}, left := bin{left}, right := bin{right},
            run{left}({self.first.args}), run{right}({self.use}))
    }}""", name

    def emit(self, left, right, imported):
        sections = [f"namespace {self.name} {{" if imported else self.source()]
        goals = ["share", "chain", "execute"]
        pairs = []
        for group, before in [(left, True), (right, False)]:
            for sample in group:
                code, name = self.binary(sample, before)
                sections.append(code)
                goals.append(name)
        for one, two in product(left, right):
            code, name = self.pair(one, two)
            pairs.append(dict(first=one.label, second=two.label, theorem=self.name + "::" + name))
            sections.append(code)
            goals.append(name)
        info = dict(first=self.first.root, second=self.second.root, saved=[spelling(r) for _, r in self.kept],
                    supplied=[dict(previous=spelling(self.prior(e).path), input=spelling(e.path), bytes=e.width)
                              for e in self.second.entries if e.initial], pairs=pairs)
        return "\n\n".join(sections) + "\n}", [self.name + "::" + name for name in goals], info


def proof(plans, first, second, *, imported=False):
    require({s.model for s in first} == {s.model for s in second}, "each object needs a partner with the same ABI")
    sections = [SOURCE]
    if imported:
        sections.append("import self::chain;")
    roots = ["C::Source::Records::Named::Chain::execute"]
    if first:
        sections.append(MACHINE)
        roots.extend(["C::Source::Records::Named::Chain::join", "C::Source::Records::Named::Joined::source"])
    checked = {}
    for key, p in plans.items():
        left = [s for s in first if s.model == key]
        right = [s for s in second if s.model == key]
        code, names, checked[key] = p.emit(left, right, imported)
        sections.append(code)
        roots.extend(names)
    return "\n\n".join(sections) + "\n", roots, checked
