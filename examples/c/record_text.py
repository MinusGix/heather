"""Propose C17 declaration boundaries. Heather consumes the entire file."""

from dataclasses import dataclass
import re

from assignments import Assignment, assignments
from k1 import require
from spelling import Proposal, propose, quote


def vec(values):
    return "[" + ", ".join(values) + "]"


def ident(name):
    require(re.fullmatch(rb"[A-Za-z_][A-Za-z0-9_]*", name), f"expected a name, got {name!r}")
    return quote(name)


def split(tokens, sep):
    out = [[]]
    for word in tokens:
        if word == sep:
            out.append([])
        else:
            out[-1].append(word)
    require(all(out), f"empty item near {sep!r}")
    return out


def binding(tokens):
    require(len(tokens) >= 2, f"expected a named declarator, got {tokens}")
    ty, name = tokens[:-1], ident(tokens[-1])
    pointer = ty[-1] == b"*"
    base = ty[:-1] if pointer else ty
    flag = str(pointer).lower()
    if ty == [b"void", b"*"]:
        spec = "opaque"
    elif len(base) == 2 and base[0] == b"struct":
        spec = f"structure({ident(base[1])}, {flag})"
    elif len(ty) == 2 and ty[0] == b"enum":
        spec = f"enumeration({ident(ty[1])})"
    elif b"unsigned" in ty:
        spec = f"words({vec(map(ident, ty))})"
    else:
        require(len(base) == 1, f"unsupported type {ty}")
        spec = f"named({ident(base[0])}, {flag})"
    return f"Binding::mk({name}, Spec::{spec})"


@dataclass(frozen=True)
class Declaration:
    kind: str
    name: str
    item: str


def declaration(words):
    def make(kind, name, value):
        return Declaration(kind, name.decode("ascii"), f"Item::{kind}({value})")

    if words[0] == b"typedef":
        if words[1:4] == [b"void", b"(", b"*"] and words[5:] == [b")", b"(", b"void", b")"]:
            return make("callback", words[4], ident(words[4]))
        return make("alias", words[-1], binding(words[1:]))
    require(len(words) >= 2 and words[0] in (b"struct", b"enum"), "expected a tag or typedef")
    tag = words[1]
    if words[0] == b"struct" and len(words) == 2:
        return make("forward", tag, ident(tag))
    require(len(words) >= 5 and words[2] == b"{" and words[-1] == b"}", f"expected a definition for {tag!r}")
    if words[0] == b"enum":
        items = []
        for entry in split(words[3:-1], b","):
            require(len(entry) == 3 and entry[1] == b"=", "expected explicit enum literals")
            items.append(f"({ident(entry[0])}, {quote(entry[2])})")
        return make("enumeration", tag, f"{ident(tag)}, {vec(items)}")
    require(words[-2] == b";", f"missing field terminator in {tag!r}")
    fields = vec(map(binding, split(words[3:-2], b";")))
    return make("structure", tag, f"{ident(tag)}, {fields}")


@dataclass(frozen=True)
class Header:
    items: tuple[Declaration, ...]
    name: str
    signature: str
    spec: str
    arguments: bytes

    @property
    def local(self):
        return self.spec != "ordinary"

    def proof(self):
        clauses = "\n".join(f"    fn d{i} → Item {{ {item.item} }}" for i, item in enumerate(self.items))
        return f"""    namespace Shared {{
{clauses}
        fn args → Signature {{ {self.signature} }}
    }}

    fn decls → Header {{
        Header::mk({vec(f"Shared::d{i}" for i in range(len(self.items)))}, Shared::args)
    }}

    theorem checked: Checked(decls) {{ by c_record_header(h := decls) }}"""


@dataclass(frozen=True)
class File:
    data: bytes
    spelling: Proposal
    header: Header
    statements: str
    effects: tuple[Assignment, ...]

    @property
    def paths(self):
        return tuple(e.path for e in self.effects)

    def proof(self, side):
        return f"""    namespace {side} {{
        fn Expanded::file → Text {{ {quote(self.data)} }}

{self.spelling.declarations("file", codes=True)}

{self.statements}

        theorem parsed: parse(Expanded::file) = Some(decls.define(Init::Phrase::statements(statements))) {{
            by c_record(checked, scanned)
        }}
    }}"""


def declarations(spelling):
    tokens = [t for t, _ in spelling.parts]
    require(not any(t in (b"#", b"%", b"?", b"\\") for t in tokens), "expected preprocessed C")
    pos = 0
    items = []
    while pos < len(tokens) and tokens[pos] not in (b"void", b"static", b"inline"):
        start = pos
        if tokens[pos + 2:pos + 3] == [b"{"]:
            pos = tokens.index(b"}", pos + 3) + 1
            require(tokens[pos:pos + 1] == [b";"], "expected ';' after definition")
        else:
            pos = tokens.index(b";", pos)
        require(start < pos, "empty declaration")
        items.append(declaration(tokens[start:pos]))
        pos += 1
    return tuple(items), tokens[pos:]


def read(data):
    spelling = propose(data)
    items, tokens = declarations(spelling)
    end = tokens.index(b"void")
    specifiers = {(): "ordinary", (b"static",): "local", (b"static", b"inline"): "static_inline",
                  (b"inline", b"static"): "inline_static"}
    spec = specifiers.get(tuple(tokens[:end]))
    require(spec, "expected void, static void, static inline void or inline static void")
    unit = tokens[end:]
    require(len(unit) > 6 and unit[0] == b"void" and unit[2] == b"(" and unit[-1] == b"}",
            "expected one complete void function")
    brace = unit.index(b"{")
    require(unit[brace - 1] == b")", "expected ')' after parameters")
    params = vec(map(binding, split(unit[3:brace - 1], b",")))
    signature = f"Signature::mk(FunctionSpec::{spec}, {ident(unit[1])}, {params})"
    head = Header(items, unit[1].decode("ascii"), signature, spec, b" ".join(unit[2:brace]))
    return File(data, spelling, head, *assignments(unit[brace + 1:-1]))
