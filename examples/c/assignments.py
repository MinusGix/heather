#!/usr/bin/env python3
"""Check a preprocessed block of field assignments, or libuv's uv__work_submit."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from k1 import ROOT, check, require
from lift_libuv import digest, save
from rapid import slice_proof
from spelling import propose, quote

PHRASE = "Source::Init::Phrase::"


@dataclass(frozen=True)
class Assignment:
    path: tuple[str, ...]
    # One identifier, the literal zero, or a postfix operator.
    rhs: str


def assignments(words):
    """Suggest grouping and paths. The proof has to consume the original tokens."""
    pos = 0

    def take():
        nonlocal pos
        require(pos < len(words), "incomplete assignment")
        pos += 1
        return words[pos - 1]

    def accept(word):
        if pos < len(words) and words[pos] == word:
            take()
            return True
        return False

    def expect(word):
        require(accept(word), f"expected {word!r} at token {pos + 1}")

    def name(allow_zero=False):
        item = take()
        require((allow_zero and item == b"0") or re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", item),
                f"expected a name at token {pos}")
        return item

    def atom(allow_zero=False):
        grouped = accept(b"(")
        item = name(allow_zero)
        if grouped:
            expect(b")")
        return item, str(grouped).lower()

    result, effects = [], []
    while pos < len(words):
        root, group = atom()
        expect(b"->")
        first = name()
        rest = []
        while accept(b"."):
            rest.append(name())
        path = tuple(x.decode("ascii") for x in (root, first, *rest))
        target = f"{PHRASE}Target::mk({quote(root)}, {group}, {quote(first)}, [{', '.join(map(quote, rest))}])"
        if accept(b"="):
            rhs, parens = atom(True)
            value = f"clear({parens})" if rhs == b"0" else f"set({quote(rhs)}, {parens})"
        else:
            rhs = take()
            require(rhs in (b"++", b"--"), f"unsupported operation at token {pos}")
            value = "update(true)" if rhs == b"++" else "update(false)"
        expect(b";")
        effects.append(Assignment(path, rhs.decode("ascii")))
        result.append(f"{PHRASE}Line::mk({target}, {PHRASE}Value::{value})")
    require(result, "expected at least one assignment")
    code = ",\n            ".join(result)
    return f"""    fn statements → List<{PHRASE}Line> {{
        [
            {code}
        ]
    }}""", tuple(effects)


def block(words):
    text, effects = assignments(words)
    return text, tuple(e.path for e in effects)


def lines(words):
    return block(words)[0]


def enqueue(hint):
    """Use the fixed two prototypes and the calls as boundaries for a proposal."""
    words = [t for t, _ in hint.parts]
    require(len(words) > 63, "expected both callback parameters and two calls")
    # These are the parameter positions in the restricted declaration.
    # Every other token, including the two calls, is checked in Heather.
    names = ", ".join(quote(words[i]) for i in (5, 10, 14, 19, 25, 31, 37, 40))
    return f"""{hint.declarations("enqueue", codes=True)}

    fn parameters → Source::Submit::Enqueue::Parameters {{
        Source::Submit::Enqueue::Parameters::mk({names})
    }}

    theorem formals: parameters.valid() {{ by c_enqueue_names(parameters) }}

{lines(words[52:-11])}"""


def client(data, submit=False, name="Loaded"):
    """A complete input with a theorem that refers to exactly those bytes."""
    require(re.fullmatch(r"[A-Z][A-Za-z_0-9]*", name), "expected a capitalized module name")
    hint = propose(data)
    if submit:
        stem, tactic = "enqueue", "submit"
        declarations = enqueue(hint)
        goals = """    theorem parsed: ByteText::read(Submit::enqueue, Expanded::enqueue) = Some(Submit::publish) {
        by c_enqueue(parameters, statements, scanned, good := formals)
    }"""
    else:
        stem, tactic = "body", "read_block"
        declarations = hint.declarations(stem) + "\n\n" + lines([t for t, _ in hint.parts])
        goals = """    theorem parsed: ByteText::read(Init::block, Expanded::body) =
        Some(Init::Phrase::statements(statements))
    {
        by c_read_block(scanned)
    }

    theorem resolve<A, P>(s: Init::Scope<A, P>): s.read(Expanded::body) =
        s.compile(Init::Phrase::statements(statements))
    {
        rw(Init::Scope::read, parsed, Option::bind_ret_l);
        Refl()
    }"""
    return f"""import examples::c::tactic::{tactic};
import std::core::result;
import std::core::option;
import std::data::list::list;

namespace C::Source::{name} {{
    fn Expanded::{stem} → Text {{ {quote(data)} }}

{declarations}

{goals}
}}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="exact preprocessed C bytes")
    parser.add_argument("--out", type=Path, required=True, help="fresh directory in the checkout")
    parser.add_argument("--libuv-submit", action="store_true", help="check a complete uv__work_submit definition")
    parser.add_argument("--name", default="Loaded", help="capitalized namespace under C::Source")
    try:
        run(parser.parse_args())
    except (OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")


def run(args):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT), "run inside the checkout root")
    data = args.input.read_bytes()
    proof = client(data, args.libuv_submit, args.name)
    out.mkdir()
    source = out / "client.hthr"
    source.write_text(proof)
    wire = source.with_suffix(".k1")
    full = check(source, wire=wire, seconds=600, arena_fuel=3_000_000_000)
    roots = [f"C::Source::{args.name}::parsed"]
    if not args.libuv_submit:
        roots.append(f"C::Source::{args.name}::resolve")
    replay = slice_proof(source, wire, roots, allow_partial=False)
    require(args.input.read_bytes() == data and source.read_text() == proof, "changed input or generated proof")
    save(out / "report.json", dict(input_sha256=digest(args.input), source_sha256=digest(source),
                                   wire_sha256=digest(wire), full=full, replay=replay))
    print(f"Checked in both kernels. See {source} and {out / 'report.json'}.")


if __name__ == "__main__":
    main()
