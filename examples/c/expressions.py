#!/usr/bin/env python3
"""Propose a parse of a preprocessed C expression. Heather checks the exact bytes and tree."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from k1 import ROOT, check, require
from lift_libuv import digest, save
from rapid import slice_proof
from read import numeral, sha256, source_text
from spelling import propose, quote

LEVELS = (b"* /", b"+ -", b">> <<", b"< > <= >=", b"== !=", b"^", b"|", b"&&", b"||")
OPS = {op: level for level, group in enumerate(LEVELS) for op in group.split()}
STANDARD = {b"uint8_t": 8, b"uint16_t": 16, b"uint32_t": 32, b"uint64_t": 64, b"size_t": 64, b"z_size_t": 64}
BUILTIN = b"__builtin_popcountll"
IMPORTS = """import examples::c::tactic::hex;
import examples::c::tactic::tokens;
import std::core::result;
import std::core::option;
import std::data::list::list;
"""
PREFIX = "C::Source::Precedence"


def names(words):
    return "[" + ", ".join(map(quote, words)) + "]"


@dataclass(frozen=True)
class Term:
    tree: str
    proof: str
    first: int
    level: int | None = None  # open left fold, or a complete unary expression

    def up(self, depth):
        """Close a fold once, at its last operand. Skip levels with no operator."""
        if self.level is None:
            base, missing = self.proof, depth
        else:
            base, missing = self.proof + ".close", depth - self.level - 1
        require(missing >= 0, "cannot raise a term to a tighter precedence")
        return f"{base}.raise({missing})" if missing else base


class Reader:
    """A proposal, with one reusable fact per distinct name and subterm."""

    def __init__(self, data, typedefs=()):
        self.scan = propose(data)
        self.words = tuple(t for t, _ in self.scan.parts)
        self.pos = 0
        self.env = STANDARD.copy()
        aliases = []
        for t, w in typedefs:
            require(re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", t) and t not in self.env and t != b"unsigned"
                    and w in (8, 16, 32, 64), f"invalid or duplicate unsigned typedef {t!r}")
            self.env[t] = w
            aliases.append(f"({quote(t)}, {w})")
        self.types = "[" + ", ".join(aliases) + ", ..standard]" if aliases else "standard"
        self.facts = {}
        for t in self.env:
            if t not in STANDARD:
                self.fact("alias", f"Name(standard, {quote(t)})", f"by c_name({quote(t)})")

    def peek(self, offset=0):
        i = self.pos + offset
        return self.words[i] if i < len(self.words) else b""

    def take(self):
        t = self.peek()
        require(t, f"unexpected end after {self.pos} tokens")
        self.pos += 1
        return t

    def accept(self, token):
        if token != self.peek():
            return False
        self.take()
        return True

    def expect(self, token):
        require(self.accept(token), f"expected {token!r} at token {self.pos + 1}, found {self.peek()!r}")

    def span(self, first):
        return names(self.words[first:self.pos])

    def fact(self, kind, goal, body):
        if goal not in self.facts:
            self.facts[goal] = f"{kind}{len(self.facts)}", body
        return self.facts[goal][0]

    def declarations(self):
        return "\n\n".join(f"    theorem {label}: {goal} {{\n        {body}\n    }}"
                           for goal, (label, body) in self.facts.items())

    def name(self, field=False):
        t = self.take()
        require(re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*", t), f"expected a name at token {self.pos}")
        env = "[]" if field else "types"
        return t, self.fact("id", f"Name({env}, {quote(t)})", f"by c_name({quote(t)})")

    def word_type(self):
        start = self.pos
        t = self.take()
        if t == b"unsigned":
            if self.accept(b"char"):
                width, body = 8, "TypeName::character"
            elif self.accept(b"int"):
                width, body = 32, "TypeName::integer"
            else:
                width, body = 32, "TypeName::single"
        else:
            require(t in self.env, f"expected an unsigned type at token {self.pos}")
            width = self.env[t]
            body = f"by c_typedef({quote(t)}, {width})"
        return width, self.fact("type", f"TypeName(types, {self.span(start)}, {width})", body)

    def number(self):
        t = self.take()
        if re.fullmatch(rb"0[xX][0-9A-Fa-f]+", t):
            n = int(t, 16)
            require(n < 2**64, "hexadecimal integer outside the reader's range")
            width = 32 if n < 2**32 else 64
        else:
            require(re.fullmatch(rb"0|[1-9][0-9]*", t), f"unsupported integer {t!r} at token {self.pos}")
            n = int(t)
            require(n < 2**63, "decimal integer outside the reader's range")
            width = 32 if n < 2**31 else 64
        signed = str(n < 1 << (width - 1)).lower()
        tree = f"Raw::number({width}, {signed}, {numeral(n)})"
        if n >= 256 and t[:2] in (b"0x", b"0X"):
            zeros = [0] * (len(t[2:]) - len(t[2:].lstrip(b"0")))
            return tree, f"by c_hex({zeros}, {(n.bit_length() - 1) % 4})"
        return tree, f"by c_literal({quote(t)}, {tree})"

    def atom(self):
        if self.peek()[:1].isdigit():
            return self.number()
        if self.accept(b"("):
            inner = self.complete()
            self.expect(b")")
            return inner.tree, f"Complete::grouped_atom({inner.proof})"
        if self.accept(BUILTIN):
            self.expect(b"(")
            inner = self.complete()
            self.expect(b")")
            return f"Raw::popcountll({inner.tree})", f"Complete::builtin({inner.proof})"
        t, id_ = self.name()
        if self.accept(b"["):
            index = self.complete()
            self.expect(b"]")
            return f"Raw::load({quote(t)}, {index.tree})", f"{id_}.subscript({index.proof})"
        if self.accept(b"->"):
            fields = [self.name(field=True)]
            while self.accept(b"->"):
                fields.append(self.name(field=True))
            path = "Path::end"
            for _, member in reversed(fields[1:]):
                path = f"{member}.then_field({path})"
            tree = f"Raw::member({quote(t)}, {names(f for f, _ in fields)})"
            return tree, f"{id_}.member({fields[0][1]}, {path})"
        return f"Raw::variable({quote(t)})", f"{id_}.variable"

    def unary(self):
        start = self.pos
        ty = None
        if self.peek() == b"(" and (self.peek(1) in self.env or self.peek(1) == b"unsigned"):
            self.take()
            width, ty = self.word_type()
            self.expect(b")")
        if ty and self.accept(b"-"):
            self.expect(b"1")
            tree = f"Raw::number({width}, false, Limit::maximum({width}))"
            body = f"{ty}.minus_one"
        elif not ty and self.accept(b"("):
            inner = self.complete()
            self.expect(b")")
            tree, body = inner.tree, f"by c_group({inner.proof})"
        else:
            first = self.pos
            tree, atom = self.atom()
            proof = self.fact("atom", f"Atom(types, {self.span(first)}, {tree})", atom)
            if ty:
                tree = f"Raw::cast({width}, {tree})"
                body = f"{ty}.convert({proof}, Refl())"
            else:
                body = f"{proof}.direct(Refl())"
        goal = f"Level(types, 0, {self.span(start)}, {tree})"
        return Term(tree, self.fact("term", goal, body), start)

    def expression(self, limit):
        left = self.unary()
        while (level := OPS.get(self.peek(), limit)) < limit:
            op = self.take()
            right = self.expression(level)
            prior = left.proof if left.level == level else left.up(level) + ".open"
            tree = f"Raw::binary({quote(op)}, {left.tree}, {right.tree})"
            body = f"by c_infix({prior}, {quote(op)}, {right.up(level)})"
            goal = f"Prefix(types, {level}, {self.span(left.first)}, {tree})"
            left = Term(tree, self.fact("prefix", goal, body), left.first, level)
        return left

    def complete(self):
        term = self.expression(len(LEVELS))
        goal = f"Complete(types, {self.span(term.first)}, {term.tree})"
        proof = self.fact("complete", goal, term.up(len(LEVELS)))
        return Term(term.tree, proof, term.first)

    def end(self):
        require(not self.peek(), f"unconsumed {self.peek()!r} at token {self.pos + 1}")


def certificate(data, typedefs=(), label="Example"):
    require(re.fullmatch(r"[A-Z][A-Za-z_0-9]*", label), "expected a capitalized namespace")
    r = Reader(data, typedefs)
    term = r.complete()
    r.end()
    return f"""{IMPORTS}
namespace {PREFIX}::{label} {{
    fn types → Types {{ {r.types} }}

{source_text("sample", data)}

{r.scan.declarations("sample", plain=True)}

{r.declarations()}

    theorem parsed: whole_text(expression(types), Expanded::sample) = Some({term.tree}) {{
        by c_parsed(scanned, c_expression({term.proof}))
    }}
}}
""", term.tree


def certificate_pair(first, second, typedefs=()):
    left, a = certificate(first, typedefs, "Original")
    right, b = certificate(second, typedefs, "Edited")
    body = left.removeprefix(IMPORTS) + right.removeprefix(IMPORTS)
    source = f"""{IMPORTS}import examples::c::tactic::same_tree;
{body}
namespace {PREFIX}::Change {{
    theorem same: Same(Original::types, Original::Expanded::sample, Edited::Expanded::sample, {a}) {{
        by c_same_tree(Original::parsed, Edited::parsed)
    }}

    theorem elaboration({{ s: Scope }}, refs: References(s)):
        whole_text(expression(Original::types), Original::Expanded::sample).bind(λ x => x.under(refs)) =
            whole_text(expression(Edited::types), Edited::Expanded::sample).bind(λ x => x.under(refs))
    {{
        same.under(refs)
    }}
}}
"""
    return source, [a, b]


def typedef(text):
    match = re.fullmatch(r"([A-Za-z_][A-Za-z_0-9]*)=(8|16|32|64)", text)
    if not match:
        raise argparse.ArgumentTypeError("expected an unsigned typedef, e.g. T=32")
    return match[1].encode(), int(match[2])


def proposal(data, typedefs):
    if len(data) == 1:
        source, tree = certificate(data[0], typedefs)
        return source, [tree], "Example::parsed"
    source, trees = certificate_pair(*data, typedefs)
    return source, trees, "Change::elaboration"


def run(args, generate=proposal):
    out = args.out.resolve()
    require(Path.cwd() == ROOT and out.is_relative_to(ROOT), "run inside the checkout and write beneath its root")
    other = getattr(args, "same_result", None) or args.same_tree
    paths = [args.input] + ([other] if other else [])
    data = [path.read_bytes() for path in paths]
    source, trees, root = generate(data, args.typedef)
    for path, tree in zip(paths, trees, strict=True):
        print(f"{path}  {tree}", flush=True)
    out.mkdir(parents=True)
    path, wire = out / "client.hthr", out / "client.k1"
    path.write_text(source)
    full = check(path, wire=wire, seconds=600, arena_fuel=3_000_000_000)
    roots = [f"{PREFIX}::{root}"]
    aliases = "Example" if len(data) == 1 else "Original"
    roots.extend(f"{PREFIX}::{aliases}::alias{i}" for i in range(len(args.typedef)))
    replay = slice_proof(path, wire, roots, allow_partial=False, ref_fuel=40_000_000)
    require(data == [p.read_bytes() for p in paths] and source == path.read_text(), "changed input or generated proof")
    inputs = [dict(path=str(p), sha256=sha256(d), tree=t) for p, d, t in zip(paths, data, trees, strict=True)]
    save(out / "report.json", dict(inputs=inputs, root=roots[0], property=getattr(args, "prove_as", None),
                                   typedefs={t.decode(): w for t, w in args.typedef},
                                   certificate_sha256=digest(path), wire_sha256=digest(wire), full=full, replay=replay))
    print(f"Both kernels checked {root}. See {path} and {out / 'report.json'}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="one expression, without a trailing semicolon")
    parser.add_argument("--typedef", type=typedef, action="append", default=[], help="assume an extra unsigned type NAME=BITS")
    parser.add_argument("--same-tree", type=Path, help="also prove an edited expression parses to the same tree")
    parser.add_argument("--out", type=Path, required=True, help="fresh directory under the checkout")
    args = parser.parse_args()
    try:
        run(args)
    except (RuntimeError, ValueError, OSError, subprocess.CalledProcessError) as e:
        parser.exit(1, f"Expression not certified. {e}\n")


if __name__ == "__main__":
    main()
