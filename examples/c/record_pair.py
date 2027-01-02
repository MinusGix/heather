#!/usr/bin/env python3
"""Compare every compatible pair of linked forwarding callers."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from k1 import ROOT, check, require
from lift_libuv import digest, save
from rapid import slice_proof
from record_ask import imports


# Two generated clients have private declaration names in common.
# Only rename these names. Leave every quoted value, in particular
# every byte of C, ELF and COFF, alone. Recheck both modules together.
QUOTED = re.compile(r'(b?"(?:[^"\\]|\\.)*"|//[^\n]*)')
LOCAL = re.compile(r"\b(Comparison|(?:Lift|Effect)::Object[0-9]+|Images::Image[0-9]+|Inputs::Caller[0-9]+)\b")


def rename(name):
    if name == "Comparison":
        return "Candidate"
    parent, leaf = name.split("::")
    return f"{parent}::Candidate{leaf}"


def qualify(text):
    chunks = QUOTED.split(text)
    for i in range(0, len(chunks), 2):
        chunks[i] = LOCAL.sub(lambda m: rename(m[0]), chunks[i])
    return "".join(chunks)


@dataclass
class Client:
    path: Path
    info: dict
    contexts: dict
    layouts: dict
    name: str

    @classmethod
    def load(cls, path, name):
        receipt = (path / "report.json").read_bytes()
        info, contexts = imports(path, False)
        require("caller" in info["inputs"] and any(c.images for c in contexts), "use two linked callers")
        require(sha256(receipt).hexdigest() == info["receipt_sha256"], "changed receipt")
        report = json.loads(receipt)
        return cls(path, info, {c.first.model: c for c in contexts}, report["first"]["contracts"], name)

    @property
    def prefix(self):
        return "Candidate" if self.name == "after" else "Comparison"

    def copy(self, out):
        files = {}
        for key, expected in self.info["modules"].items():
            original = self.path / key
            raw = original.read_bytes()
            require(sha256(raw).hexdigest() == expected, f"changed input {original}")
            dst = out / self.name / key
            dst.parent.mkdir(parents=True, exist_ok=True)
            source = raw.decode()
            if self.name == "after":
                quoted = QUOTED.findall(source)
                source = qualify(source)
                require(QUOTED.findall(source) == quoted, "changed quoted data")
            dst.write_text(source)
            files[dst] = digest(dst)
        return files

    def counters(self, key):
        return {(row["field"], row["bytes"]): row["initial"] for row in self.layouts[key]["fields"]
                if row["initial"] is not None}

    def arguments_for(self, key, target, base="a"):
        counters = self.counters(key)
        other = target.counters(key)
        require(counters.keys() == other.keys(), f"{key} needs the same input counters")
        return ", ".join([base, *(counters[k] for k in other)])

    def family(self, key, bind, args):
        tag = self.name.title()
        images = self.contexts[key].images
        m = key.upper()
        stem = f"{self.prefix}::Chain::{m}"
        choices = ", ".join(f"link{i}" for i in images)
        arms = "\n".join(f"            link{i} => {stem}::Image{i}::built({args}).artifact()," for i in images)
        return f"""    inductive {tag} {{ {choices} }}

    fn {self.name}({bind}, i: {tag}) → Forward::Artifact(Comparison::First::{m}::model,
        Comparison::Outer::Expanded::file, Comparison::Outer::label,
        {stem}::first({args}), {stem}::second({args}, {stem}::argument(a))) {{
        match i {{
{arms}
        }}
    }}"""


def compare(key, left, right):
    a, b = left.contexts[key], right.contexts[key]
    bind = a.first.bind
    orig = a.first.args
    edit = left.arguments_for(key, right)
    m = key.upper()
    bodies = [client.family(key, bind, args) for client, args in ((left, orig), (right, edit))]
    for side in ("First", "Second"):
        old = f"Comparison::{side}::{m}"
        new = f"Candidate::{side}::{m}"
        bodies.append(f"""    theorem {side.lower()}_revision:
        Revision(Comparison::First::{m}::model, Comparison::{side}::Old::Expanded::file,
            Candidate::{side}::Old::Expanded::file)
    {{
        Revision::mk(Comparison::{side}::decls, {old}::interface, {old}::declared,
            {old}::old, {new}::old, λ a => by c_reorder)
    }}""")
    f, g = f"Comparison::Chain::{m}", f"Candidate::Chain::{m}"
    bodies.append(f"""    theorem edits({bind}):
        Forward::Edits(Comparison::First::{m}::model,
            {f}::first({orig}), {f}::second({orig}, {f}::argument(a)),
            {g}::first({edit}), {g}::second({edit}, {g}::argument(a)))
    {{
        Forward::Edits::mk(first_revision, second_revision, Refl(), Refl())
    }}

    theorem all({bind}, i: Before, j: After):
        Forward::Comparable(before({orig}, i), after({orig}, j))
    {{
        edits({orig}).pair(before({orig}, i), after({orig}, j))
    }}""")
    name = "C::Source::Records::Versions::" + m
    code = f"namespace {name} {{\n" + "\n\n".join(bodies) + "\n}"
    return code, name + "::all", dict(original=a.images, revised=b.images, pairs=len(a.images) * len(b.images))


def generate(left, right):
    require(left.info["inputs"]["caller"] == right.info["inputs"]["caller"], "caller files differ")
    m = {k for k, v in left.contexts.items() if v.images}
    n = {k for k, v in right.contexts.items() if v.images}
    require(m == n and m, "supply the same set of compiled data models")
    sections = ["""import examples::c::tactic::revision;
import examples::c::two_calls::paired;
import std::data::bitvec::resize;"""]
    for client in (left, right):
        for path in ["first::comparison", "second::comparison", "chain", "caller", "driver"]:
            sections.append(f"import self::{client.name}::{path};")
    code, names, tables = ["\n".join(sections)], [], {}
    for key in sorted(m):
        text, root, tables[key] = compare(key, left, right)
        code.append(text)
        names.append(root)
    return "\n\n".join(code) + "\n", names, tables


def negative_controls(out, left, right, models):
    """Make the two machines share the wrong abstract inputs."""
    from field_checks import refuses

    code = ["""import self::pairs;
import self::before::chain;
import self::after::chain;
import self::before::first::comparison;
import self::before::caller;
import examples::c::two_calls::paired;
import std::data::bitvec::resize;"""]
    names = []
    for key in models:
        m = key.upper()
        f, g = f"Comparison::Chain::{m}", f"Candidate::Chain::{m}"
        ctx = left.contexts[key].first
        other = left.arguments_for(key, right, "other")
        same = left.arguments_for(key, right)
        args = ctx.args
        tests = {
            "first": (f"{g}::first({other})", f"{g}::second({same}, {g}::argument(a))"),
            "second": (f"{g}::first({same})", f"{g}::second({same}, {g}::argument(other))"),
        }
        code.append(f"namespace C::Source::Records::Versions::{m} {{")
        for stride, (first, second) in tests.items():
            name = "changed_" + stride + "_" + key
            names.append(name)
            code.append(f"""    theorem {name}({ctx.bind}, other: Args):
        Forward::Edits(Comparison::First::{m}::model,
            {f}::first({args}), {f}::second({args}, {f}::argument(a)), {first}, {second})
    {{
        edits({args})
    }}""")
        name = "wrong_caller_" + key
        names.append(name)
        code.append(f"""    theorem {name}({ctx.bind}, i: Before):
        Forward::Artifact(Comparison::First::{m}::model, b"", Comparison::Outer::label,
            {f}::first({args}), {f}::second({args}, {f}::argument(a)))
    {{
        before({args}, i)
    }}
}}""")
    errors = refuses(out / "incorrect.hthr", "\n\n".join(code) + "\n", names, marker="edits(")
    print(f"Rejected all {len(errors)} incorrect connections and caller files.")
    return names


def run(first, second, out, controls):
    require(Path.cwd() == ROOT and out.resolve().is_relative_to(ROOT) and not out.exists(),
            "run at the checkout root with a fresh output directory")
    clients = [Client.load(first, "before"), Client.load(second, "after")]
    source, roots, tables = generate(*clients)
    out.mkdir()
    hashes = {p: h for client in clients for p, h in client.copy(out).items()}
    path, wire = out / "pairs.hthr", out / "pairs.k1"
    path.write_text(source)
    hashes[path] = digest(path)
    full = check(path, wire=wire, seconds=1800, arena_fuel=3_000_000_000)
    replay = slice_proof(path, wire, roots, allow_partial=False, ref_fuel=250_000_000)
    negatives = negative_controls(out, *clients, tables) if controls else []
    for client in clients:
        require(imports(client.path, False)[0] == client.info, f"changed input {client.path}")
    require(all(digest(p) == h for p, h in hashes.items()), "changed proof")
    save(out / "report.json", dict(inputs={c.name: c.info for c in clients}, models=tables, controls=negatives, full=full,
        replay=replay, generated={str(p.relative_to(out)): h for p, h in hashes.items()}, wire_sha256=digest(wire)))
    for k, counts in tables.items():
        print(f"{k}  {len(counts['original'])} × {len(counts['revised'])} = {counts['pairs']} pairs")
    print(f"Both kernels checked {len(roots)} universal theorems. See {out / 'report.json'}.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original", type=Path)
    cli.add_argument("revised", type=Path)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--controls", action="store_true", help="try changing each set of arguments and the caller")
    args = cli.parse_args()
    try:
        run(args.original, args.revised, args.out, args.controls)
    except (OSError, RuntimeError, ValueError, KeyError, TypeError, IndexError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
