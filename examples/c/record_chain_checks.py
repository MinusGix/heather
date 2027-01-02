"""The two-callee proof rules, including a renamed pointer and a read after a store."""

from argparse import Namespace
from copy import deepcopy

from field_checks import refuses
from k1 import check, require
from rapid import slice_proof
import record_chain as chain
from record_chain_proof import SOURCE, proof
from record_infer import propose
from record_proof import PREFIX, client
from record_text import read


def unit(out, name, raw, info):
    path = out / (name + ".c")
    path.write_bytes(raw)
    file = read(raw)
    return chain.Unit(path, file, {"lp64": info}, {"lp64": propose(file, "lp64", info)})


def declarations(out, raw, model, name):
    code, _ = client(read(raw), None, {"lp64": model}, namespace=PREFIX + name + "::")
    path = out / (name.lower() + ".hthr")
    path.write_text(code)
    check(path)


def exercise(tmp, source, proposal):
    out = tmp / "two_calls"
    out.mkdir()
    args = Namespace(out=out, opt="O2", compile=[], first_object=[], second_object=[])
    left = unit(out, "set", source, proposal)
    prefix = source[:source.index(b"void link_nodes")]
    body = b"void advance(Node *p) { p->count++; }"
    info = dict(proposal, function="advance", params=[("p", ("pointer", "Node"))])
    right = unit(out, "advance", prefix + body, info)
    plans = chain.plan(left, right)
    generated = {}
    _, roots, _ = left.generate(args, "first", 0, generated)
    _, extra, _ = right.generate(args, "second", 0, generated, [("p", "next")])
    code, goals, report = proof(plans, [], [])
    require(report["lp64"]["saved"] == ["p->next"] and report["lp64"]["supplied"] == [
        dict(previous="head->count", input="p->count", bytes=4)], report)
    path = out / "chain.hthr"
    path.write_text(code)
    wire = path.with_suffix(".k1")
    check(path, wire=wire)
    slice_proof(path, wire, list(dict.fromkeys(roots + extra + goals)), False, ref_fuel=250_000_000)

    # Same complete field layout and tag, a different declaration list.
    more = dict(info, aliases={**info["aliases"], "extra_t": ("unsigned", "uint")})
    declarations(out, prefix + b"typedef unsigned int extra_t;\n" + body, more, "More")

    # Same widths and offsets, a distinct struct type.
    other = deepcopy(info)
    other["aliases"] = {"Node": ("record", "Other")}
    other["records"]["Other"] = other["records"].pop("Node")
    other["records"]["Other"]["fields"][0]["type"] = ("pointer", "Other")
    other["params"] = [("p", ("pointer", "Other"))]
    declarations(out, prefix.replace(b"struct Node", b"struct Other") + body, other, "Other")

    cases = []
    tests = [SOURCE, "import self::chain;\nimport self::more;\nimport self::other;",
             "namespace C::Source::Records::Comparison::Chain::LP64 {"]
    same = 'same: a.base(b"head") = b.base(b"p")'
    for goal, target, address in [("different_address", "Second", "Refl()"),
                                  ("different_declarations", "More", "same"),
                                  ("different_tag", "Other", "same")]:
        cases.append(goal)
        tests.append(f"""    theorem {goal}(a, b: Args, {same}):
        Named::Shared(First::LP64::model, First::Old::Expanded::file, a, b"head", {target}::Old::Expanded::file, b, b"p")
    {{
        by c_share(First::LP64::old, First::LP64::declared, {target}::LP64::old, {target}::LP64::declared, {address})
    }}""")
    tests.append("""    theorem wrong_member:
        Named::Corresponds(First::LP64::model, First::Old::Expanded::file, b"head", b"head->count",
            Second::Old::Expanded::file, b"p", b"p->next")
    {
        by c_correspond(First::LP64::old.signature_of(First::LP64::declared),
            Second::LP64::old.signature_of(Second::LP64::declared))
    }""")
    cases.append("wrong_member")
    wrong = """Named::Invocation::mk(Second::Old::Expanded::file, b, b"p", Second::LP64::Inferred::fields(b, 0))"""
    for name, invocation, keep in [
        ("zero_counter", wrong, "[]"),
        ("wrong_pointer", "second(a, b)", '[(b"p->next", Init::Input::pointer(b"Node", None))]'),
        ("overwritten", "second(a, b)", '[(b"p->count", Init::Input::unsigned(4, a.words(b"n").resize(32)))]'),
    ]:
        cases.append(name)
        tests.append(f"""    theorem {name}(a, b: Args, {same}):
        Named::Chain(First::LP64::model, first(a), {invocation}, {keep})
    {{
        by c_chain(share(a, b, same), First::LP64::old.signature_of(First::LP64::declared),
            Second::LP64::old.signature_of(Second::LP64::declared))
    }}""")
    errors = refuses(out / "wrong.hthr", "\n\n".join(tests) + "\n}\n", cases,
                     "different declarations", "can change a requested field", marker="c_chain")
    require(all("no instance" in error for error in errors[2:6]), errors)
    print(f"  rejected {len(cases)} incorrect links between calls")
    return len(cases)
