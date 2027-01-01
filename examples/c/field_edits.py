#!/usr/bin/env python3
"""Prove two preprocessed field blocks equivalent in a supplied layout."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from assignments import lines
from k1 import ROOT, check, require
from lift_libuv import save
from rapid import slice_proof
from read import sha256
from spelling import propose, quote


def fields(pairs):
    """Reject duplicate JSON names, even in nested tables."""
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate table entry")
    return result


def symbol(key):
    require(isinstance(key, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", key), f"expected an identifier, got {key!r}")
    return quote(key.encode("ascii"))


def uint(value, bits=64):
    require(type(value) is int and 0 <= value < 1 << bits, f"expected a {bits}-bit unsigned value")
    return str(value)


def kind(spec, key=None):
    """Keep fields symbolic. A pointer key denotes the value supplied at execution."""
    require(isinstance(spec, dict), "expected a field or input description")
    operand = key is not None
    keys = spec.keys() - ({"value"} if operand else {"at"})
    require(len(keys) == 1 and keys <= {"unsigned", "tag", "pointer"}, f"invalid type {spec}")
    typ = next(iter(keys))
    tag = spec[typ]
    if typ == "unsigned":
        require(type(tag) is int and tag in (4, 8), "expected four or eight bytes")
        ty = str(tag)
    else:
        ty = symbol(tag)
    if not operand:
        return f"Kind::{typ}({ty})"
    if typ == "pointer":
        require("value" not in spec, "pointer values are symbolic")
        value = symbol(key)
    else:
        bits = 64 if tag == 8 else 32
        value = uint(spec["value"], bits) if "value" in spec else f"args.bits{bits}({symbol(key)})"
    return f"Input::{typ}({ty}, {value})"


def layout(data):
    table = json.loads(data, object_pairs_hook=fields)
    require(isinstance(table, dict) and table.keys() == {"objects", "inputs"}, "expected objects and inputs")
    objects, inputs = table["objects"], table["inputs"]
    require(isinstance(objects, dict) and isinstance(inputs, dict) and objects, "expected at least one object")
    require(objects.keys().isdisjoint(inputs), "a root name also occurs as an input")
    roots = []
    for name, item in objects.items():
        key = symbol(name)
        require(isinstance(item, dict) and item.keys() == {"size", "fields"} and isinstance(item["fields"], dict),
                f"expected size and fields for {name}")
        members = []
        for path, spec in item["fields"].items():
            ids = ", ".join(map(symbol, path.split(".")))
            ty = kind(spec)
            require("at" in spec, f"missing byte offset for {path}")
            members.append(f"Member::mk([{ids}], {uint(spec['at'])}, {ty})")
        fields_text = ",\n                ".join(members)
        roots.append(f"Root::mk({key}, {key}, {uint(item['size'])}, [\n                {fields_text}\n            ])")
    roots_text = ",\n            ".join(roots)
    params = ",\n            ".join(f"({symbol(name)}, {kind(spec, name)})" for name, spec in inputs.items())
    return f"""    struct Arguments {{
        bits32: Text → u32,
        bits64: Text → u64,
    }}

    fn scope(args: Arguments) → Scope<Text, Text> {{
        Scope::mk([
            {roots_text}
        ], [
            {params}
        ])
    }}"""


def block(name, data):
    hint = propose(data)
    code = lines([word for word, _ in hint.parts])
    return f"""    namespace {name} {{
        fn Expanded::body → Text {{ {quote(data)} }}

{hint.declarations('body')}

{code}

        theorem resolved(args: Arguments):
            scope(args).read(Expanded::body) = Some(scope(args).lower(statements))
        {{
            by c_resolve(scanned)
        }}
    }}"""


def client(before, after, table):
    return f"""import examples::c::tactic::resolve;
import examples::c::tactic::equivalent;
import std::core::option;
import std::core::result;
import std::data::list::list;

namespace C::Source::Init::Edit {{
{layout(table)}

{block('Before', before)}

{block('After', after)}

    theorem preserves(args: Arguments, e: Env<Text, Text>):
        Interchangeable(e, scope(args), Before::Expanded::body, e, scope(args), After::Expanded::body)
    {{
        by c_equivalent(Before::resolved(args), After::resolved(args))
    }}
}}
"""


def run(args):
    out = args.out
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT), "run inside the checkout root")
    files = dict(before=args.before, after=args.after, layout=args.layout)
    inputs = {key: path.read_bytes() for key, path in files.items()}
    proof = client(inputs["before"], inputs["after"], inputs["layout"])
    out.mkdir()
    source = out / "comparison.hthr"
    wire = source.with_suffix(".k1")
    source.write_text(proof)
    full = check(source, wire=wire, seconds=600, arena_fuel=3_000_000_000)
    replay = slice_proof(source, wire, ["C::Source::Init::Edit::preserves"], allow_partial=False)
    require(inputs == {key: path.read_bytes() for key, path in files.items()} and source.read_text() == proof,
            "changed input or generated proof")
    save(out / "report.json", dict(inputs={k: sha256(v) for k, v in inputs.items()}, source_sha256=sha256(proof.encode()),
                                   wire_sha256=sha256(wire.read_bytes()), full=full, replay=replay))
    print(f"Proved for all bindings in the supplied layout. See {source} and {out / 'report.json'}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("layout", type=Path, help="JSON object and input descriptions")
    parser.add_argument("--out", type=Path, required=True, help="a fresh directory in the checkout")
    try:
        run(parser.parse_args())
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
