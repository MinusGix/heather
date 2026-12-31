"""Compare signed or unsigned C return expressions without a machine-code premise."""

import json
import re
import subprocess

from compile_commands import DIALECTS, Unsupported
from k1 import check, verify_replay
from read import TARGETS, sha256, source_text
from scalar_ast import witness
from scalar_condition import Condition
from scalar_source import intervals, overflow

HEADER = """import examples::c::scalar::counter;
import std::core::option;
import std::data::list::list;
import std::tactic::bv_decide;

namespace C::Object::Scalar::Edit {"""

COMMON = """    theorem symbol: Old::tree.id = New::tree.id { Refl() }

    theorem types: signature(Old::tree) = signature(New::tree) { Refl() }"""

CHANGE = """    theorem same: Refines(Old::input, Old::tree, New::input, New::tree) {
        Refines::mk(Old::parsed, New::parsed, symbol, types,
            λ x y => Preserves::mk(λ ok => by bv_decide, λ ok => by bv_decide))
    }

    theorem keeps(x, y, z: u32, h: Old::input.evaluate(x, y) = Some(z)):
        New::input.evaluate(x, y) = Some(z)
    {
        same.keeps(x, y, z, h)
    }"""

TOTAL = """    theorem total: Total(Old::input, Old::tree) {
        Total::mk(Old::parsed, λ x y => by bv_decide)
    }

    theorem kept: Total(New::input, New::tree) { same.total(total) }"""


def side(folder, label):
    raw = (folder / "receipt.json").read_bytes()
    r = json.loads(raw)
    if r.get("mode") != "scalar" or r.get("status") not in ("import checked", "contract checked"):
        raise Unsupported(f"need a checked --scalar import in {folder}")
    try:
        verify_replay(folder, "loaded", dict(r["checked"], certificate_sha256=r["graph_sha256"],
                                            wire_sha256=r["wire_sha256"]))
    except RuntimeError as error:
        raise Unsupported(str(error)) from None
    data = (folder / "expanded.i").read_bytes()
    if sha256(data) != r["input_sha256"]:
        raise Unsupported(f"{folder}/expanded.i differs from the recorded input")
    (target,) = (k for k, name in TARGETS.items() if name == r["target"])
    policy = r["overflow"]
    if (r["std"] not in DIALECTS or policy not in ("strict", "wrap")
            or r["preprocess"] and overflow(r.get("build", {}).get("arguments", r["preprocess"])) != policy):
        raise Unsupported(f"unexpected integer profile in {folder}")
    name = r["function"]
    start, end = r["definition"]
    if not 0 <= start < end <= len(data):
        raise Unsupported(f"invalid definition in {folder}")
    spans = intervals(data, (start, end), name)
    fields = {k: data[slice(*loc)] for k, loc in spans.items()}
    if ({k: list(loc) for k, loc in spans.items()} != r["spans"] or sha256(fields["body"]) != r["definition_sha256"]
            or {k: sha256(b) for k, b in fields.items()} != r["interval_sha256"]):
        raise Unsupported(f"changed scalar definition or aliases in {folder}")
    facts = {k: r[k] for k in ("function", "target", "std", "overflow", "input_sha256", "spans", "interval_sha256")}
    facts["receipt_sha256"] = sha256(raw)
    # Re-propose the tree. No proof text or expression in a receipt becomes code.
    ast = witness(name, fields, target, r["std"], record=facts)
    lines = "\n\n".join(source_text(k, b) for k, b in fields.items())
    aliases = ", ".join("Expanded::" + k for k in fields if k != "body")
    return f"""    namespace {label} {{
{lines}

        fn input → Input {{ Input::mk(Source::Scalar::Overflow::{policy}, [{aliases}], Expanded::body) }}

        fn tree → Source::Scalar::Definition {{ {ast} }}

        theorem parsed: input.parse() = Some(tree) {{ Refl() }}
    }}""", facts


def words(pair):
    args = [int(x, 0) for x in pair]
    if not all(-(2 ** 31) <= x < 2 ** 32 for x in args):
        raise Unsupported("expected two 32-bit argument words")
    return tuple(x % 2 ** 32 for x in args)


def read_condition(opt):
    predicate, facts = side(opt.when, "Gate")
    x, y = words(opt.defined_at or ("0", "0"))
    return Condition(predicate, facts, x, y, opt.exact)


def suggestions(text):
    """A diagnostic can suggest an input, but supplies no proof."""
    for block in text.split("bv_decide: the goal can be false")[1:]:
        vals = dict(re.findall(r"^\s*([xy]) = ([0-9]+)\s*$", block, re.M))
        if vals:
            yield words((vals.get("x", "0"), vals.get("y", "0")))


def different(x, y, lost, condition=False):
    actual = "None" if lost else f"Some(New::tree.evaluate(New::input.mode, {x}, {y}).bits)"
    goals = f"""    theorem revised: New::input.evaluate({x}, {y}) = {actual} {{ Refl() }}

    theorem different: Counterexample(Old::input, New::input, {x}, {y}) {{
        Counterexample::mk(Old::tree.evaluate(Old::input.mode, {x}, {y}).bits, Refl(), Refl())
    }}"""
    if condition:
        return goals + f"""

    theorem inside: Gate::input.permits({x}, {y}) = true {{ Refl() }}

    theorem refutes(assumed: Within({Condition.args("Old", "New", "tree")})): Empty {{
        assumed.fails(inside, different)
    }}"""
    return goals + """

    theorem refutes(assumed: Refines(Old::input, Old::tree, New::input, New::tree)): Empty {
        different.refutes(assumed)
    }"""


def omitted(x, y):
    return f"""    theorem same: Common(Old::input, New::input, {x}, {y}) {{
        Common::mk(Old::tree.evaluate(Old::input.mode, {x}, {y}).bits, Refl(), Refl())
    }}

    theorem outside: Gate::input.permits({x}, {y}) = false {{ Refl() }}

    theorem refutes(assumed: Exact({Condition.args("Old", "New", "tree")})): Empty {{
        impossible_tf(assumed.allows(same).symm.trans(outside))
    }}"""


def compare_sources(opt):
    left, a = side(opt.old, "Old")
    right, b = side(opt.new, "New")
    x, y = words(opt.defined_at or ("0", "0"))
    witness = f"""    theorem populated: Example(Old::input) {{
        example({x}, {y}, Old::parsed, Refl())
    }}"""
    metadata = opt.out / "receipt.json"
    info = dict(rule="scalar", old=a, new=b, defined_at=[x, y], status="unchecked")
    if opt.when:
        condition = read_condition(opt)
        info["condition"] = condition.receipt()
        imports = "import examples::c::scalar::within;\nimport std::core::bool;\n"
        body = [imports + HEADER, left, right, COMMON, condition.definitions(),
                "    theorem params: signature(Old::tree).snd = signature(Gate::tree).snd { Refl() }"]
        goals = [condition.source()]
    else:
        body = [HEADER, left, right, COMMON]
        goals = [witness, CHANGE] + ([TOTAL] if opt.prove_as else [])

    def save():
        metadata.write_text(json.dumps(info, indent=2) + "\n")

    def attempt(label, goals):
        path = opt.out / (label + ".hthr")
        wire = path.with_suffix(".k1")
        path.write_text("\n\n".join([*body, *goals]) + "\n}\n")
        with path.with_suffix(".log").open("w") as log:
            result = check(path, wire=wire, seconds=900, stderr=log)
        return dict(**result, certificate_sha256=sha256(path.read_bytes()), wire_sha256=sha256(wire.read_bytes()))

    opt.out.mkdir(parents=True)
    save()
    try:
        report = attempt("comparison", goals)
    except subprocess.CalledProcessError:
        log = opt.out / "comparison.log"
        for p, q in dict.fromkeys(suggestions(log.read_text())):
            candidates = [("undefined", different(p, q, True, opt.when)),
                          ("different result", different(p, q, False, opt.when))]
            if opt.exact:
                candidates.append(("excluded agreement", omitted(p, q)))
            for reason, claim in candidates:
                try:
                    refutation = attempt("counterexample", [claim])
                except subprocess.CalledProcessError:
                    continue
                info.update(status="refuted", reason=reason, arguments=[p, q], counterexample=refutation)
                save()
                if reason == "excluded agreement":
                    raise Unsupported(f"Exactness refuted at ({p}, {q}). The condition excludes a common defined "
                                      f"result. See the checked counterexample in {opt.out}.") from None
                explanation = "The revision is undefined" if reason == "undefined" else "The return values differ"
                raise Unsupported(f"Replacement refuted at ({p}, {q}). {explanation} where the old result is defined. "
                                  f"See the checked counterexample in {opt.out}.") from None
        raise Unsupported(f"Could not establish scalar replacement. See {log}.") from None
    info.update(status="checked", checked=report, proof_sha256=report["certificate_sha256"],
                wire_sha256=report["wire_sha256"])
    if opt.prove_as:
        info["contract"] = dict(name="defined", theorem="C::Object::Scalar::Edit::kept")
    save()
    if opt.when:
        print(f"Both versions of {a['function']} agree and are defined whenever {condition.facts['function']} "
              f"returns nonzero. See {opt.out / 'comparison.hthr'}.")
        if opt.exact:
            print("This covers exactly the inputs with a common defined result.")
    else:
        print(f"The replacement preserves every defined result of {a['function']}. See {opt.out / 'comparison.hthr'}.")
    if opt.prove_as:
        print("Both functions are defined for every input.")
