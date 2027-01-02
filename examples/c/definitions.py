#!/usr/bin/env python3
"""Certify the exact parse of a preprocessed C definition, optionally comparing two spellings."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from expressions import PREFIX, run, typedef
from k1 import require
from read import source_text
from spelling import quote
from statements import Node, Statements, separated


IMPORTS = """import examples::c::tactic::definition;
import std::core::result;
import std::core::option;
import std::data::list::list;
"""
MODES = {b"default": "external", b"hidden": "hidden", b"internal": "internal", b"protected": "protected"}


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
            return "[]", "Syntax::Parameters::void"
        if self.accept(b")"):
            return "[]", "Syntax::Parameters::empty(Refl())"
        items = []
        while True:
            ptr = self.accept(b"const")
            width, ty = self.word_type()
            if ptr:
                self.expect(b"*")
            t, name = self.name()
            kind, proof = ("array", "Syntax::Argument::array") if ptr else ("word", "c_value_param")
            items.append(Node(f"({quote(t)}, Param::{kind}({width}))", f"{proof}({ty}, {name})"))
            if not self.accept(b","):
                break
        self.expect(b")")
        first, tail = separated(items)
        values = "[" + ", ".join(x.tree for x in items) + "]"
        return values, f"c_parameters(Syntax::Argument::first({first}, {tail}))"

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
        params, ps = self.parameters()
        block = self.block()
        self.end()
        body = f"Command::block({block.tree})"
        goal = f"Syntax::Routine(types, {self.span(start)}, {width}, {quote(word)}, {params}, {vis}, {body})"
        proof = self.fact("routine", goal, f"Syntax::Routine::check({ty}, {name}, {attr}, {ps}, {block.proof})")
        return Definition(link, width, word, params, vis, body, storage, proof)


def certificate(data, typedefs=(), label="Example"):
    require(re.fullmatch(r"[A-Z][A-Za-z_0-9]*", label), "expected a capitalized namespace")
    r = Function(data, typedefs)
    d = r.definition()
    source = f"""{IMPORTS}
namespace {PREFIX}::{label} {{
    fn types → Types {{ {r.types} }}

{source_text("sample", data)}

{r.scan.declarations("sample", plain=True)}

{r.declarations()}

    theorem parsed: {d.certificate("Expanded::sample")} {{
        by c_definition(Syntax::Storage::{d.storage}, {d.routine}, scanned)
    }}
}}
"""
    return source, d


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
    parser.add_argument("--same-tree", type=Path, help="prove a second file has the same parsed definition")
    parser.add_argument("--out", type=Path, required=True, help="fresh directory under the checkout")
    args = parser.parse_args()
    try:
        run(args, proposal)
    except (RuntimeError, ValueError, OSError, subprocess.CalledProcessError) as e:
        parser.exit(1, f"Definition not certified. {e}\n")


if __name__ == "__main__":
    main()
