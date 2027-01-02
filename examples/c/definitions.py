#!/usr/bin/env python3
"""Certify the parse, typed graph or result of a preprocessed C function."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from contracts import ORDERS
from expressions import PREFIX, run, typedef
from k1 import require
from read import source_text
from spelling import quote
from statements import Assignment, Node, Statements, separated


IMPORTS = """import examples::c::tactic::definition;
import std::core::result;
import std::core::option;
import std::data::list::list;
"""
TYPING = """import examples::c::tactic::translate;
import examples::c::syntax::subject;
"""
EXTREMUM = "import examples::c::select::answer;\n"
MODES = {b"default": "external", b"hidden": "hidden", b"internal": "internal", b"protected": "protected"}


@dataclass(frozen=True)
class Argument:
    name: bytes
    kind: str
    width: int


@dataclass(frozen=True)
class Definition:
    link: str
    width: int
    name: bytes
    params: str
    visibility: str
    body: str
    storage: str
    routine: str
    locals: tuple[tuple[bytes, int], ...]
    arguments: tuple[Argument, ...]
    assignments: tuple[Assignment, ...]

    @property
    def slots(self):
        return "[" + ", ".join(f"({quote(t)}, {w})" for t, w in self.locals) + "]"

    def certificate(self, text):
        return (f"Syntax::Parsed(types, {self.link}, {text}, {self.width}, {quote(self.name)}, "
                f"{self.params}, {self.visibility}, {self.body})")

    def term(self, imports):
        return (f"Definition::mk({self.width}, {quote(self.name)}, {self.params}, "
                f"{imports}, {self.visibility}, {self.body})")


class Function(Statements):
    def storage(self):
        if self.accept(b"inline"):
            self.expect(b"static")
            return "Some(true)", "inline_static"
        if not self.accept(b"static"):
            return "None", "external"
        if self.accept(b"inline"):
            return "Some(true)", "static_inline"
        return "Some(false)", "local"

    def visibility(self):
        if not self.accept(b"__attribute__"):
            return None
        for t in (b"(", b"(", b"visibility", b"(", b'"'):
            self.expect(t)
        mode = self.take()
        require(mode in MODES, f"unsupported visibility {mode!r}")
        for t in (b'"', b")", b")", b")"):
            self.expect(t)
        return mode

    def parameters(self):
        self.expect(b"(")
        if self.accept(b"void"):
            self.expect(b")")
            return "[]", "Syntax::Parameters::void", ()
        if self.accept(b")"):
            return "[]", "Syntax::Parameters::empty(Refl())", ()
        items, arguments = [], []
        while True:
            ptr = self.accept(b"const")
            width, ty = self.word_type()
            if ptr:
                self.expect(b"*")
            t, name = self.name()
            kind, proof = ("array", "Syntax::Argument::array") if ptr else ("word", "c_value_param")
            arguments.append(Argument(t, kind, width))
            items.append(Node(f"({quote(t)}, Param::{kind}({width}))", f"{proof}({ty}, {name})"))
            if not self.accept(b","):
                break
        self.expect(b")")
        first, tail = separated(items)
        values = "[" + ", ".join(x.tree for x in items) + "]"
        return values, f"c_parameters(Syntax::Argument::first({first}, {tail}))", tuple(arguments)

    def definition(self):
        link, storage = self.storage()
        start = self.pos
        width, ty = self.word_type()
        mode = self.visibility()
        word, name = self.name()
        if mode:
            vis, attr = f"Some({quote(mode)})", f"Syntax::Attribute::present(Syntax::Mode::{MODES[mode]})"
        else:
            vis, attr = "None", f"c_unmarked({name})"
        params, ps, arguments = self.parameters()
        block = self.block()
        self.end()
        body = f"Command::block({block.tree})"
        goal = f"Syntax::Routine(types, {self.span(start)}, {width}, {quote(word)}, {params}, {vis}, {body})"
        proof = self.fact("routine", goal, f"Syntax::Routine::check({ty}, {name}, {attr}, {ps}, {block.proof})")
        return Definition(link, width, word, params, vis, body, storage, proof,
                          tuple(self.slots), arguments, tuple(self.assignments))


def component(r, d, label, text, env, *, expanded="", tail=""):
    """Supply the expression reader with the same bytes and types as the public claim."""
    require(re.fullmatch(r"[A-Z][A-Za-z_0-9]*", label), "expected a capitalized namespace")
    scan = r.scan.declarations("sample", plain=True, text=text)
    return f"""
namespace {PREFIX}::{label} {{
    fn types → Types {{ {env} }}
{expanded}
{scan}

{r.declarations()}

    theorem parsed: {d.certificate(text)} {{
        by c_definition(Syntax::Storage::{d.storage}, {d.routine}, scanned)
    }}
{tail}}}
"""


def certificate(data, typedefs=(), label="Example", *, typed=False, order=None):
    r = Function(data, typedefs)
    d = r.definition()
    includes = IMPORTS + (TYPING if typed or order else "") + (EXTREMUM if order else "")
    tail = typed_body(d, "Expanded::sample", order=order) if typed or order else ""
    expanded = "\n" + source_text("sample", data) + "\n"
    return includes + component(r, d, label, "Expanded::sample", r.types, expanded=expanded, tail=tail), d


def certificate_pair(first, second, typedefs=()):
    left, a = certificate(first, typedefs, "Original")
    right, b = certificate(second, typedefs, "Edited")
    body = left.removeprefix(IMPORTS) + right.removeprefix(IMPORTS)
    source = f"""{IMPORTS}import examples::c::tactic::same_definition;
{body}
namespace {PREFIX}::Change {{
    theorem same: Syntax::SameDefinition(Original::types, {a.link}, Original::Expanded::sample,
        Edited::Expanded::sample, {a.width}, {quote(a.name)}, {a.params}, {a.visibility}, {a.body})
    {{
        by c_same_definition(Original::parsed, Edited::parsed)
    }}

    theorem elaboration(imports: List<Prototype>):
        Syntax::read_as(Original::types, imports, {a.link}, {quote(a.name)}, Original::Expanded::sample) =
        Syntax::read_as(Edited::types, imports, {a.link}, {quote(a.name)}, Edited::Expanded::sample)
    {{
        same.read(imports)
    }}
}}
"""
    return source, [a, b]


def typed_body(d, text, *, imports="[]", graph=None, order=None):
    """Check the inferred statement, optionally against an independent function graph."""
    bindings = f"Bindings::mk(Names::mk({d.params}, {d.slots}), {d.width}, {imports})"
    body = f"""
    fn defn → Definition {{ {d.term(imports)} }}
    fn scope → Bindings {{ {bindings} }}
    fn computed → Typing::InScope(scope, defn.body) {{ c_in_scope(scope, defn.body) }}

    theorem typed: defn.statements() = Some(computed.stmt) {{
        by c_statements(defn, computed.stmt, body := computed.valid)
    }}

    theorem closed: computed.stmt.closed() = true {{ Refl() }}
    fn subject → Syntax::Subject {{ Syntax::Subject::mk(types, {d.link}, {quote(d.name)}, {text}) }}
"""
    if graph is None:
        graph = "graph"
        body += """
    fn graph → C::Function {{ C::Function::of_body(scope.signature(), computed.stmt, closed) }}
"""
    body += f"""
    theorem loaded: subject.Reads({graph}) {{
        parsed.graph({imports}).trans(Syntax::finished(typed, closed))
    }}
"""
    if order is not None:
        require(order in ORDERS, "unknown order")
        body += f"""
    theorem correct: Select::Extremum(subject, {d.width}, Select::Order::{order}) {{
        by c_extremum_paths(subject, {d.width}, Select::Order::{order}, computed.stmt, closed, loaded)
    }}
"""
    return body


def semantic(data, typedefs, order=None, *, prefix=""):
    """Elaborate one definition or show agreement for two different programs."""
    pair = len(data) == 2
    require(not pair or order, "give an order when comparing results")
    labels = ["Original", "Edited"] if pair else ["Example"]
    source, terms = IMPORTS + TYPING, []
    if order:
        source += EXTREMUM
    includes = source
    for contents, label in zip(data, labels, strict=True):
        code, d = certificate(contents, typedefs, prefix + label, typed=True, order=order)
        source += code.removeprefix(includes)
        terms.append(d)
    root = "Example::correct" if order else "Example::loaded"
    if pair:
        source += f"""
namespace {PREFIX}::{prefix}Change {{
    theorem equivalent: Select::Equivalent({prefix}Original::subject, {prefix}Edited::subject, {terms[0].width}) {{
        Select::agree({prefix}Original::correct, {prefix}Edited::correct)
    }}
}}
"""
        root = "Change::equivalent"
    return source, [f"{d.storage}  {d.term('[]')}" for d in terms], prefix + root


def proposal(data, typedefs):
    if len(data) == 1:
        source, d = certificate(data[0], typedefs)
        terms, root = [d], "Example::parsed"
    else:
        source, terms = certificate_pair(*data, typedefs)
        root = "Change::elaboration"
    return source, [f"{d.storage}  {d.term('imports')}" for d in terms], root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="a single definition without includes or line markers")
    parser.add_argument("--typedef", type=typedef, action="append", default=[], help="assume unsigned NAME=BITS")
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--same-tree", type=Path, help="prove a second file has the same parsed definition")
    kind.add_argument("--typed", action="store_true", help="infer and check a closed graph with no imports")
    kind.add_argument("--prove-as", choices=ORDERS, help="prove the result for two unsigned arguments of equal width")
    parser.add_argument("--same-result", type=Path, help="also prove a second definition agrees (requires --prove-as)")
    parser.add_argument("--out", type=Path, required=True, help="fresh directory under the checkout")
    args = parser.parse_args()
    if args.same_result and not args.prove_as:
        parser.error("--same-result requires --prove-as")
    try:
        if args.prove_as or args.typed:
            run(args, lambda data, types: semantic(data, types, args.prove_as))
        else:
            run(args, proposal)
    except (RuntimeError, ValueError, OSError, subprocess.CalledProcessError) as e:
        parser.exit(1, f"Definition not certified. {e}\n")


if __name__ == "__main__":
    main()
