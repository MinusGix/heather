#!/usr/bin/env python3
"""Compare two C imports by checking a rule on both sets of expanded bytes."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from compile_commands import Unsupported
from k1 import ROOT, check
from read import sha256, source_text
from typedefs import lines


COMMON = """    fn graph → Function { Source::read_in(old.types, [], old.name, old.bytes).get(Triv) }
    theorem left: old.Reads(graph) { Refl() }
    theorem right: new.Reads(graph) { Refl() }
    theorem same: Contract::Equivalent(old, new, graph.sig) {
        Contract::common(old, new, graph, left, right)
    }"""
SPLIT = """    fn tree → Source::Body { Source::analyze_in(old.types, [], old.name, old.bytes).get(Triv) }
    fn form → Flow::Guard(tree.sig) { Contract::guard(tree.stmt).get(Triv) }
    theorem left: old.TreeAt(tree.sig, form.original()) { Refl() }
    theorem right: new.TreeAt(tree.sig, form.changed()) { Refl() }
    theorem same: Contract::Equivalent(old, new, tree.sig) {
        Contract::split_guard(old, new, form, left, right)
    }"""
WRITE = """    fn stores → Store::Procedure { Source::read_procedure(old.types, old.name, old.bytes).get(Triv) }
    fn direct → Contract::Put32(old) { Contract::put32(old, stores, Refl(), Refl()) }
    theorem same: Contract::Network(old, new) {
        Contract::network(old, new, direct, Refl(), Refl())
    }"""
RULES = {"same-graph": COMMON, "split-guard": SPLIT, "write-be32": WRITE}
KEEP_SEARCH = """    theorem kept: Contract::First(new) {
        Contract::still_first(new, form, right, Refl())
    }"""


def interval(expanded, span, lower, upper, digest):
    start, end = span
    if type(start) is not int or type(end) is not int or not lower <= start < end <= upper:
        raise Unsupported(f"invalid expanded source interval {span!r}")
    text = expanded[start:end]
    if sha256(text) != digest:
        raise Unsupported(f"the bytes in expanded.i at {span!r} have changed")
    return text


def subject(folder, side, mode):
    """Rebuild from the quoted spans. No graph or proof term is read from the import."""
    record = (folder / "receipt.json").read_bytes()
    info = json.loads(record)
    if info["mode"] != mode or info.get("imports") or info.get("dependencies"):
        raise Unsupported(f"{folder} needs to be a {mode} import without local callees")
    name = info["function"]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name):
        raise Unsupported(f"expected a C identifier in {folder}")
    expanded = (folder / "expanded.i").read_bytes()
    if sha256(expanded) != info["input_sha256"]:
        raise Unsupported(f"{folder}/expanded.i differs from the recorded input")
    data = interval(expanded, info["definition"], 0, len(expanded), info["definition_sha256"])
    header = info["type_source"]
    model = header["model"]
    if model not in ("lp64", "llp64"):
        raise Unsupported(f"unknown data model in {folder}")
    last = 0
    for d in header["declarations"]:
        text = interval(expanded, d["span"], last, info["definition"][0], d["sha256"])
        if d["text"].encode("ascii") != text or not re.fullmatch(rb"[\t\r\n -~]+", text):
            raise Unsupported(f"expected the quoted ASCII typedef in {folder}")
        last = d["span"][1]
    part = [f'    fn Lines::{side} → List<Source::Text> {{ {lines(header["declarations"])} }}',
            f'    fn Types::{side} → Source::Types {{ Source::Typedef::read(DataModel::{model}, Lines::{side}).get(Triv) }}',
            source_text(side, data),
            f'    fn {side} → Contract::Input {{ Contract::Input::mk(Types::{side}, b"{name}", Expanded::{side}) }}']
    facts = {k: info[k] for k in ("function", "target", "std", "mode", "input_sha256", "definition", "definition_sha256")}
    facts.update(model=model, receipt_sha256=sha256(record))
    return part, facts


def example(spec, steps):
    raw, x, y = map(json.loads, spec)

    def natural(n):
        if type(n) is not int or n < 0:
            raise Unsupported("expected a nonnegative integer")
        return n

    x, y = natural(x), natural(y)
    if not isinstance(raw, list) or x == y or steps <= 0:
        raise Unsupported("give a list of arguments, two different answers and a positive step count")
    given, args = [], []
    for item in raw:
        if isinstance(item, list):
            value = str([natural(i) for i in item])
            given.append(f"Contract::Argument::array({value})")
        else:
            value = str(natural(item))
            given.append(f"Contract::Argument::number({value})")
        args.append(value)
    values = "(" + ", ".join([*args, "()"]) + ")" if args else "()"
    parts = ['    fn given → List<Contract::Argument> { [' + ", ".join(given) + '] }']
    for tag, side, answer in [("first", "old", x), ("second", "new", y)]:
        parts.append(f"""    fn Code::{tag} → Function {{
        Source::read_in({side}.types, [], {side}.name, {side}.bytes).get(Triv)
    }}
    fn Values::{tag} → Args(Code::{tag}.sig) {{ {values} }}
    theorem Result::{tag}: Contract::Observation({side}, given, {answer}) {{
        Contract::observe({side}, given, {answer}, Code::{tag}, (), Values::{tag}, {answer}, {steps},
            Refl(), Refl(), Refl(), Refl())
    }}""")
    parts.append(f"""    theorem different: Contract::Different(old, new, given, {x}, {y}) {{
        Contract::Different::mk(Result::first, Result::second, Refl())
    }}""")
    return "\n\n".join(parts), {"arguments": raw, "old": x, "new": y, "steps": steps}


def compare(old, new, rule, folder, *, witness=None, steps=16, prove_as=None):
    stores = rule == "write-be32"
    module = "network" if stores else "compare"
    if witness is not None:
        module = rule = "witness"
        claim, observed = example(witness, steps)
    else:
        claim = RULES[rule]
    if prove_as:
        if rule != "split-guard" or prove_as != "find_byte":
            raise Unsupported("--prove-as find_byte requires --rule split-guard")
        module = "transfer_search"
        claim += "\n\n" + KEEP_SEARCH
    left, a = subject(old, "old", "procedure" if stores else "function")
    right, b = subject(new, "new", "word_copy" if stores else "function")
    opening = f"""// Generated by examples/c/compare.py. Check the selected C and its build assumptions.
import examples::c::source::typedef;
import examples::c::contract::{module};
import std::core::option;

namespace C::Change {{"""
    program = "\n\n".join([opening, *left, *right, claim]) + "\n}\n"
    folder.mkdir(parents=True)
    path = folder / "comparison.hthr"
    wire = folder / "comparison.k1"
    receipt = folder / "receipt.json"
    path.write_text(program)
    info = {"rule": rule, "old": a, "new": b, "status": "unchecked", "proof_sha256": sha256(path.read_bytes())}
    if witness is not None:
        info["witness"] = observed
    if prove_as:
        info["contract"] = {"name": prove_as, "theorem": "C::Change::kept", "statement": "Contract::First(new)"}
    receipt.write_text(json.dumps(info, indent=2) + "\n")
    try:
        report = check(path, wire=wire, seconds=600)
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr)
        raise Unsupported(f"Could not establish {rule}. Inspect {path}. The comparison is inconclusive.") from None
    info.update(status="checked", checked=report, wire_sha256=sha256(wire.read_bytes()))
    receipt.write_text(json.dumps(info, indent=2) + "\n")
    if witness is not None:
        print(f"On {observed['arguments']}, {a['function']} returns {observed['old']} in the original "
              f"and {b['function']} returns {observed['new']} in the replacement. See C::Change::different in {path}.")
        return
    print(f"Checked {rule} for {a['function']} and {b['function']}. See C::Change::same in {path}.")
    if stores:
        print("Both write the same four bytes and preserve the same neighbors under the copy contract.")
    else:
        print("Both accept the same finite results and modeled faults for every argument in this fragment.")
    if prove_as:
        print("C::Change::kept proves first match for the replacement on every readable prefix.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("old", type=Path, help="original --load directory")
    cli.add_argument("new", type=Path, help="replacement --load directory")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--rule", choices=[*RULES, "scalar"], default="same-graph")
    mode.add_argument("--witness", nargs=3, metavar=("ARGUMENTS", "OLD", "NEW"),
                      help="check two different answers on a JSON array of unsigned words or arrays")
    cli.add_argument("--steps", type=int, help="execution budget per witness in graph steps (default 16)")
    from scalar_condition import options
    options(cli, source=True)
    cli.add_argument("--prove-as", choices=["find_byte", "defined"],
                     help="transfer first match through split-guard or totality through scalar replacement")
    cli.add_argument("--out", type=Path, required=True, help="new directory for the comparison")
    opt = cli.parse_args()
    if Path.cwd() != ROOT or opt.out.exists():
        cli.error("run from the Heather root and choose a new output directory")
    if opt.steps is not None and not opt.witness:
        cli.error("--steps applies only to --witness")
    if (opt.defined_at or opt.when or opt.prove_as == "defined") and opt.rule != "scalar":
        cli.error("--when, --defined-at and --prove-as defined require --rule scalar")
    if opt.exact and not opt.when:
        cli.error("--exact requires --when DIR")
    if opt.when and opt.prove_as:
        cli.error("--when proves definedness on the admitted calls. Omit --prove-as.")
    if opt.prove_as == "find_byte" and opt.rule != "split-guard":
        cli.error("--prove-as find_byte requires --rule split-guard")
    try:
        if opt.rule == "scalar":
            from scalar_compare import compare_sources
            compare_sources(opt)
            return
        compare(opt.old, opt.new, opt.rule, opt.out, witness=opt.witness,
                steps=16 if opt.steps is None else opt.steps, prove_as=opt.prove_as)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
