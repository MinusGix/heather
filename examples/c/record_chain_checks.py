"""The two-callee proof rules, including a renamed pointer and a read after a store."""

from argparse import Namespace
from copy import deepcopy
from pathlib import Path
from shlex import quote

from field_checks import refuses
from k1 import check, require
from rapid import slice_proof
import record_chain as chain
from record_caller_proof import caller
from record_chain_proof import SOURCE, proof
from record_chain_questions import Caller, buffer, header
from record_questions import Context
from record_infer import propose
from record_proof import PREFIX, client
from record_text import read
import record_replacements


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


FORWARD = """import examples::c::tactic::forward_record;
import examples::c::tactic::resident;
import x86::Thread::View::{ View };
"""

SPACE = "C::Source::Records::Comparison::Chain::Registers"


def passing(name, abi, src, reg, *, target="Second", dest="p"):
    return f"""    theorem {name}(s: Store::Space, map: Object::Transfer::Layout(s), a, b: Args, v, u: View,
        args: Call::Input::Arguments(map, First::LP64::interface, a, Object::Target::{abi}, v),
        same: a.base(b"{src}") = b.base(b"{dest}"),
        moved: Object::Target::{abi}.first(u) = v.gpr.{reg}):
        Call::Input::Arguments(map, {target}::LP64::interface, b, Object::Target::{abi}, u)
    {{
        by c_forward_record(args, same, moved)
    }}"""


def resident(name, x, y):
    return f"""    theorem {name}(v: View, a, b, c, d, x, y: Linear,
        kept: Object::Work::Resident::mk([a, b], [], v.kept) = Object::Work::Resident::mk([c, d], [], v.kept)):
        {x} = {y}
    {{
        by c_resident(kept)
    }}"""


def forwarding(good):
    if good:
        tests = [
            passing("head", "sysv", "head", "rdi"), passing("tail", "sysv", "tail", "rsi"),
            passing("win", "windows", "tail", "rdx"), resident("saved", "b", "d"),
        ]
    else:
        tests = [
            passing("neighbor", "sysv", "head", "rsi"),
            passing("other_abi", "sysv", "tail", "rdx"),
            passing("integer", "sysv", "n", "rdx"),
            passing("wrong_pointer", "windows", "tail", "rdx", dest="q"),
            passing("extra_args", "sysv", "head", "rdi", target="First", dest="head"),
            resident("wrong_slot", "b", "c"), resident("absent", "x", "y"),
        ]
    return "\n\n".join([f"namespace {SPACE} {{", *tests, "}\n"]), [
        item.split("(")[0].split()[-1] for item in tests]


def revisions(out, ctx, folder, raw):
    """Reuse a caller with independent edits to its two source files."""
    top = header(False) + record_replacements.header(False)
    first, second = out / "first edit.c", out / "second edit.c"
    first.write_bytes((folder / "after.c").read_bytes().replace(b"    p->data = data;\n", b""))
    advance = (folder / "advance.c").read_bytes()
    second.write_bytes(advance.replace(b"packet->", b"(packet)->"))
    line = f"replace first {quote(str(first))} second {quote(str(second))}"
    body, names, edits = record_replacements.buffer(line, 1, [ctx], out)
    require(len(names) == 2 and set(edits) == {"first", "second"}, "expected two edited functions")
    path, wire = out / "same.hthr", out / "same.k1"
    path.write_text(top + body)
    check(path, wire=wire, seconds=600, arena_fuel=3_000_000_000)
    slice_proof(path, wire, names, False, ref_fuel=250_000_000)

    # Submit different contents under the same filenames. Only the
    # successful first buffer can use the result of the original proof.
    for i, (side, path, src, theorem, evidence) in enumerate([
        ("first", first, raw.replace(b"p->kind = kind;", b"p->kind = 0;"), "same", "Permutation::Solution"),
        ("first", first, raw.replace(b"p->length = length;", b""), "same", "Permutation::Solution"),
        ("second", second, advance.replace(b"++", b"--"), "same", "Permutation::Solution"),
        ("second", second, advance.replace(b"advance", b"other"), "parsed", "different declarations"),
    ]):
        path.write_bytes(src)
        body, _, _ = record_replacements.buffer(f"replace {side} {quote(str(path))}", i + 2, [ctx])
        refuses(out / f"rejected{i}.hthr", top + body, theorem, marker=evidence)
    for side in edits:
        require((out / edits[side]["file"]).read_bytes() != Path(edits[side]["path"]).read_bytes(),
                "the earlier file snapshot was not retained")
    return 4


def questions(tmp):
    """Update a field, carry another through a call and leave a third alone."""
    folder = Path(__file__).parent / "record" / "packet"
    out = tmp / "packet"
    out.mkdir()
    args = Namespace(out=out, opt="O2", compile=[], first_object=[], second_object=[])
    number, wide = ("unsigned", "uint"), ("unsigned", "ulong")
    pointer, opaque = ("pointer", "Packet"), ("opaque", "void")
    fields = [dict(name="kind", at=0, type=number), dict(name="length", at=8, type=wide),
              dict(name="data", at=16, type=opaque)]
    info = dict(aliases={}, enums={}, records={"Packet": dict(size=24, align=8, fields=fields)})
    raw = (folder / "before.c").read_bytes().replace(b"    p->data = data;\n", b"")
    left = unit(out, "set", raw, dict(info, function="describe",
                params=[("kind", number), ("length", wide), ("p", pointer), ("data", opaque)]))
    right = unit(out, "advance", (folder / "advance.c").read_bytes(),
                 dict(info, function="advance", params=[("packet", pointer)]))
    plans = chain.plan(left, right)
    _, _, first = left.generate(args, "first", 0, {})
    right.generate(args, "second", 0, {}, [("packet", "kind")])
    (out / "chain.hthr").write_text(proof(plans, [], [])[0])
    (out / "caller.hthr").write_text(caller((folder / "deliver.c").read_bytes(), "deliver", plans)[0])

    ctx = Caller(Context.load("lp64", first["contracts"]["lp64"], ()), "packet", ())
    top = header(False)
    good, roots = top, []
    for i, q in enumerate(("p->length == length + 1", "p->kind == kind", "keep p->data",
                           "p->kind == kind && keep p->data && p->length == length + 1")):
        body, goals = buffer(q, i, [ctx])
        good += body
        roots.extend(goals)
    path, wire = out / "answer.hthr", out / "answer.k1"
    path.write_text(good)
    check(path, wire=wire, arena_fuel=3_000_000_000)
    slice_proof(path, wire, roots, False, ref_fuel=250_000_000)

    bad, names = top, []
    for i, q in enumerate(("p->length == length", "p->length == length - 1", "p->length == old + 1",
                           "p->kind == 3", "p->data == data", "keep p->length", "keep p->kind",
                           "packet->length == length + 1", "p->length == data + 1")):
        body, _ = buffer(q, i, [ctx])
        name = f"post{i}"
        names.append(name)
        bad += body.split("\n\n    theorem resolved", 1)[0].replace("theorem solve(", f"theorem {name}(") + "\n}\n"
    errors = refuses(out / "wrong.hthr", bad, names, marker="c_predict_chain")
    require(all("there is no instance" in e or "the function can write this field" in e for e in errors), errors)
    return len(names) + revisions(out, ctx, folder, raw)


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
    valid, names = forwarding(True)
    path.write_text(FORWARD + code + "\n" + valid)
    goals = [*goals, *(SPACE + "::" + name for name in names)]
    wire = path.with_suffix(".k1")
    check(path, wire=wire, arena_fuel=3_000_000_000)
    slice_proof(path, wire, list(dict.fromkeys(roots + extra + goals)), False, ref_fuel=250_000_000)

    wrong_args, names = forwarding(False)
    errors = refuses(out / "registers.hthr", FORWARD + SOURCE + "\n" + wrong_args, names, marker="c_forward_record")
    require(all("there is no instance" in error for error in errors), errors)
    print(f"  rejected {len(names)} incorrect register claims")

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
    return len(cases) + len(names)
