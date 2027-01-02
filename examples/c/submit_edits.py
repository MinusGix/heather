#!/usr/bin/env python3
"""Prove every reordering in uv__work_submit and compare the resulting object bytes."""

import itertools
import json

from field_checks import refuses
from k1 import require
from read import sha256, source_text
import assignments
import lift_input
import pool_source
import spelling
import submit_inputs
import submit_source
import threadpool_objects

FIELDS = (b"loop", b"work", b"done")
SYMBOLS = ("uv__work_submit", "uv_queue_work")


def store(field):
    return b"w->" + field + b" = " + field + b";"


def changes(src):
    section = b"\n  ".join(map(store, FIELDS))
    require(src.count(section) == 1, "expected three adjacent job stores")
    edits = {"order_" + "".join(str(i) for i in order):
             src.replace(section, b"\n  ".join(store(FIELDS[i]) for i in order))
             for order in itertools.permutations(range(3))}
    require(edits.pop("order_012") == src and len(set(edits.values()) | {src}) == 6, "missing ordering")
    return edits


def measure(obj, target):
    """Raw symbol intervals, including possible padding in COFF. Exclude relocation metadata."""
    data = obj.read_bytes()
    result = dict(object=sha256(data))
    for name in SYMBOLS:
        table, first, size, local = lift_input.ordinary(data, name, target)
        lo = table[2] + first
        body = data[lo:lo + size]
        require(not local and len(body) == size, "expected a complete external definition")
        result[name] = dict(bytes=size, body=sha256(body))
    return result


def collect(clients, out):
    items = submit_inputs.collect(clients, out)
    variants = changes(source(items))
    for build in json.loads((clients / "receipt.json").read_bytes())["builds"]:
        key = build["platform"] + "_" + build["compiler"]
        item = items[key]
        item["compile"] = build["platform"], build["units"]["pool"]["compile"]
        seen = threadpool_objects.observe(out / key / "orders", item, "enqueue", changes, measure)
        for name, text in variants.items():
            require(seen[name]["source"] == sha256(text), "wrong compiled edit")
        item["report"]["orders"] = seen
        for symbol in SYMBOLS:
            matches = [name for name in variants if seen[name][symbol] == seen["original"][symbol]]
            print(key, symbol, "identical intervals", matches, flush=True)
    return items



IMPORTS = """import examples::c::submit::stability;
import examples::c::tactic::submit;
import examples::c::tactic::resolve;
import examples::c::tactic::equivalent;
import std::core::result;
import std::data::list::list;
import std::core::option;

"""
NAMESPACE = "namespace C::Source::Submit::Edits {\n"


def trial(label, text, goal):
    return f"""
    namespace {label} {{
        {source_text('enqueue', text)}
        {assignments.enqueue(spelling.propose(text))}

        fn code → Code {{ parameters.scope().lower(statements) }}

        theorem parsed: ByteText::read(enqueue, Expanded::enqueue) = Some(code) {{
            by c_enqueue(parameters, statements, scanned, good := formals)
        }}

        theorem {goal}(e: Init::Env<Base, Arg>):
            Store::Writes::Equivalent(e.actions(publish), e.actions(code))
        {{
            by c_reorder
        }}
"""


def source(items):
    originals = {item["parts"]["enqueue"] for item in items.values()}
    require(len(originals) == 1, "expected identical expanded helper definitions")
    return next(iter(originals))


def entered(key, label):
    return f"""
        theorem {key}_{label}(syms: Symbols, s: Store::Space, m: Store::Pointers::Heap, a: Args):
            Observed::{key}::source.change(Expanded::enqueue).enter(syms, s, m, a) =
            Observed::{key}::source.enter(syms, s, m, a).map(λ r => r.change(code))
        {{
            checked.enter(Observed::{key}::parsed, syms, s, m, a)
        }}
"""


def propose(items):
    body = []
    for label, text in changes(source(items)).items():
        body.append(trial(label, text, "same"))
        body.append("        theorem checked: Edit(Expanded::enqueue, code) { Edit::mk(parsed, same) }\n")
        body.extend(entered(key, label) for key in items)
        body.append("    }\n")
    original = "\n".join(submit_source.definitions(k, v) for k, v in items.items())
    return (IMPORTS + "namespace C::Source::Submit::Observed {\n" + original + "}\n\n"
            + NAMESPACE + "".join(body) + "}\n")


def roots(items):
    base = "C::Source::Submit::"
    return [*submit_source.roots(items),
            *(base + "Edits::" + name + "::checked" for name in changes(source(items))),
            *(base + name for name in ("Edit::replace", "Replaced::application", "Replaced::machine"))]


def controls(out, key, item):
    src = item["parts"]["enqueue"]
    body, tests = [], []
    for field in FIELDS:
        for how, replacement in (("drop", b""), ("clear", b"w->" + field + b" = 0;")):
            name = how + "_" + field.decode()
            body.append(trial("reject_" + name, src.replace(store(field), replacement), name) + "    }\n")
            tests.append(name)
    refuses(out / f"reject_{key}.hthr", IMPORTS + NAMESPACE + "".join(body) + "}\n", tests, marker="c_reorder")
    print(key, "rejected", len(tests), "type-correct changes to the result", flush=True)
    return tests


if __name__ == "__main__":
    pool_source.main(__doc__, "orders", collect, propose, controls, roots=roots)
