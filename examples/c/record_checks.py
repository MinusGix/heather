"""Exercise the file-to-file tactic independently of a C compiler."""

import argparse

from field_checks import refuses
from k1 import check, require
from rapid import slice_proof
import record_chain_checks
import record_client
import record_infer
import record_questions
from record_proof import PREFIX, client
from record_text import read

SOURCE = b"""typedef struct Node Node;
struct Node {
    Node *next;
    unsigned int count;
};

void link_nodes(Node *head, Node *tail, unsigned int n) {
    head->next = tail;
    head->count = n;
}
"""

POINTER = ("pointer", "Node")
COUNT = ("unsigned", "uint")
# Each candidate offset and type in this fixture must be derivable
# from SOURCE. The ordinary command gets a proposal from Clang.
PROPOSAL = dict(aliases={"Node": ("record", "Node")}, enums={}, function="link_nodes",
                params=[("head", POINTER), ("tail", POINTER), ("n", COUNT)],
                records={"Node": dict(size=16, align=8, fields=[
                    dict(name="next", at=0, type=POINTER), dict(name="count", at=8, type=COUNT)])})


def change(text):
    return SOURCE[:SOURCE.index(b"    head")] + text + b"\n}\n"


def proof(a, b):
    return client(read(a), read(b), {"lp64": PROPOSAL})[0]


def schedule(tmp):
    cases = [
        ("displaced", "p", "p", "map.at(p) + bv(4, 64)", "4", "true", "different field displacement"),
        ("width", "p", "p", "map.at(p) + bv(8, 64)", "8", "true", "there is no instance"),
        ("direction", "p", "p", "map.at(p) + bv(8, 64)", "4", "false", "there is no instance"),
        ("overlap", "p", "offset(p, 8)", "map.at(p) + bv(8, 64)", "4", "true", "possibly overlapping"),
        ("alias", "q", "p", "map.at(q) + bv(8, 64)", "4", "true", "possibly overlapping"),
    ]
    sections = ["""import examples::c::tactic::emit;
import std::data::list::list;
import x86::Thread::Pieces;

namespace C::Store::Writes::BadOrder {"""]
    for name, base, dst, address, width, up, _ in cases:
        post = f"bump(offset({base}, 8), 4, true)"
        first = f"set(word({dst}, 4, 7))"
        sections.append(f"""
    theorem {name}({{ s: Space }}, map: Object::Transfer::Layout(s), p, q: Address):
        map.Models([{first}, {post}], [
            Object::Effect::Update::adjust({address}, {width}, {up}),
            Object::Effect::Update::write(Object::Effect::Put::mk(map.at({dst}), 4, 7))])
    {{
        by c_schedule([{post}, {first}])
    }}""")
    sections.append("}\n")
    errors = refuses(tmp / "bad_order.hthr", "\n".join(sections), [row[0] for row in cases], marker="c_schedule")
    for row, error in zip(cases, errors, strict=True):
        require(row[-1] in error, error)
    return len(cases)


def linkage(tmp):
    for spelling in (b"static", b"static inline", b"inline static"):
        tag = spelling.decode("ascii").replace(" ", "_")
        src = SOURCE.replace(b"void link_nodes", spelling + b" void link_nodes")
        text = proof(src, src)
        path = tmp / f"{tag}.hthr"
        path.write_text(text)
        check(path)
        # Keep the token stream but lie about the definition in its header.
        claim = text.split("    namespace New {", 1)[0] + "}\n"
        spec = read(src).header.spec
        wrong = claim.replace("FunctionSpec::" + spec, "FunctionSpec::ordinary")
        errors = refuses(tmp / f"wrong_{tag}.hthr", wrong, "parsed", marker="c_record")
        require("different declarations, signature or body" in errors[0], errors)
    return 3


def effects(tmp):
    imports = """import self::nodes;
import examples::c::tactic::effect;
import examples::c::tactic::span;
import std::core::option;
import std::data::list::list;
import std::data::bitvec::resize;

namespace C::Source::Records::Comparison::LP64 {
"""
    link = 'Store::Writes::ptr(Store::offset(a.base(b"head"), 0), Some(a.base(b"tail")))'
    count = 'Store::Writes::word(Store::offset(a.base(b"head"), 8), 4, a.words(b"n").resize(32))'

    def claim(name, updates, original=True):
        src, side = ("Old", "left") if original else ("New", "right")
        return f"""
    theorem {name}(a: Args): Assigns(model, {src}::Expanded::file, a, [{updates}]) {{
        by c_implements(loads(a).{side})
    }}
"""

    writes = link + ", " + count
    good = claim("first", writes) + claim("second", writes, False) + f"""
    theorem run_second(a: Args, s: Store::Space, m: Store::Pointers::Heap,
        live: Store::Region(s, a.base(b"head"), 16, true)):
        Produces(model, New::Expanded::file, a, s, m, [{writes}])
    {{
        Assigns::writes(second(a), m, by c_writes(live))
    }}
"""
    path = tmp / "effects.hthr"
    path.write_text(imports + good + "}\n")
    check(path)
    cases = dict(lost=link, duplicate=link + ", " + link,
                 wrong_argument=writes.replace('b"tail"', 'b"head"'),
                 wrong_width=writes.replace("4, a.words", "8, a.words").replace("resize(32)", "resize(64)"))
    bad = "".join(claim(name, updates) for name, updates in cases.items())
    errors = refuses(tmp / "bad_effects.hthr", imports + bad + "}\n", list(cases), marker="c_implements")
    require(all("there is no instance" in e for e in errors), errors)
    return len(cases)


def members(tmp):
    imports = """import self::nodes;
import examples::c::tactic::contract;
import examples::c::tactic::member;
import std::core::option;
import std::data::bitvec::resize;
import std::data::list::list;

namespace C::Source::Records::Comparison::LP64 {
    fn changes(a: Args) → Changes {
        let p := a.base(b"head");
        [
            Store::Writes::FieldChange::store(Store::Writes::ptr(Store::offset(p, 0), Some(a.base(b"tail")))),
            Store::Writes::FieldChange::store(Store::Writes::word(Store::offset(p, 8), 4, a.words(b"n").resize(32)))
        ]
    }
"""
    ptr = 'pointer(b"Node", Some(a.base(b"tail")))'
    count = 'unsigned(4, a.words(b"n").resize(32))'

    def claim(name, query, value):
        return f"""
    theorem {name}(a: Args, s: Store::Space, m: Store::Pointers::Heap,
        h: Established(model, New::Expanded::file, a, changes(a), s, m)):
        Member(model, New::Expanded::file, a, h.out, b"{query}", Init::Input::{value})
    {{
        by c_member(new.signature_of(declared), h)
    }}
"""

    good = """
    theorem checked_fields(a: Args): Contract(model, New::Expanded::file, a, changes(a)) {
        by c_contract(loads(a).right)
    }
""" + claim("copied", "head->count", count) + claim("linked", "(head) -> next", ptr)
    path = tmp / "members.hthr"
    path.write_text(imports + good + "}\n")
    check(path)
    cases = [
        ("missing", "head->gone", count, "Located"),
        ("root", "other->count", count, "Located"),
        ("extra", "head->count++", count, "Located"),
        ("wrong_object", "tail->next", ptr, "Pick"),
        ("wrong_input", "head->next", ptr.replace("tail", "head"), "Pick"),
        ("width", "head->count", count.replace("4,", "8,").replace("32", "64"), "Pick"),
        ("enum_value", "head->count", 'tag(b"State", a.words(b"n").resize(32))', "different C type"),
        ("target", "head->next", ptr.replace("Node", "void"), "different C type"),
    ]
    bad = "".join(claim(*row[:3]) for row in cases)
    errors = refuses(tmp / "bad_members.hthr", imports + bad + "}\n", [r[0] for r in cases], marker="c_member")
    for row, error in zip(cases, errors, strict=True):
        require(row[-1] in error, error)
    return len(cases)


def bad_placements(out):
    """A correct selector for head->count cannot justify the wrong location or kind."""
    claims = [
        ("root", "tail", "count", 8, "unsigned(4)"),
        ("field", "head", "next", 8, "unsigned(4)"),
        ("offset", "head", "count", 4, "unsigned(4)"),
        ("size", "head", "count", 8, "unsigned(8)"),
        ("kind", "head", "count", 8, 'tag(b"State")'),
    ]
    parts = ["""import self::comparison;
import examples::c::tactic::selector;
import std::data::list::list;

namespace C::Source::Records::Comparison::LP64 {"""]
    for test, base, field, at, kind in claims:
        parts.append(f"""
    theorem {test}: C::Tactic::Query::Located(interface, b"head->count",
        (b"{base}", Init::Member::mk([b"{field}"], {at}, Init::Kind::{kind}))) {{
        by c_located(query1)
    }}""")
    parts.append("}")
    errors = refuses(out / "bad_placement.hthr", "\n".join(parts) + "\n", [t[0] for t in claims], marker="c_located")
    require(all("the field has a different root or layout" in e for e in errors), errors)
    return len(claims)


def inference(tmp):
    """Infer one contract from one parsed file without assuming a revision."""
    out = tmp / "single"
    out.mkdir()
    file = read(SOURCE)
    module, base = client(file, None, {"lp64": PROPOSAL}, selectors=True)
    require("New::" not in module and "theorem same(" not in module, module)
    (out / "comparison.hthr").write_text(module)
    guess = record_infer.propose(file, "lp64", PROPOSAL)
    proposals = {"lp64": guess}
    parts, roots, report = record_infer.proof(proposals, False, [])
    require([f["field"] for f in report["lp64"]["fields"]] == ["head->next", "head->count"], report)
    require(roots == [PREFIX + "LP64::Inferred::" + g for g in ("original", "old_result")], roots)
    (out / "contracts.hthr").write_text(parts["contracts.hthr"])
    header = """import self::comparison;
import self::contracts;
import examples::c::tactic::source_result;
import std::core::option;
import std::data::bitvec::resize;

namespace C::Source::Records::Comparison::LP64 {
"""
    lookup = """    theorem copied_count(a: Args, s: Store::Space, m: Store::Pointers::Heap,
        live: Named::Writable(model, Old::Expanded::file, a, s, b"head")):
        Member(model, Old::Expanded::file, a, Inferred::old_result(a, s, m, live, Triv).out,
            b"head->count", Init::Input::unsigned(4, a.words(b"n").resize(32)))
    {
        by c_result(Inferred::old_result(a, s, m, live, Triv))
    }
"""
    source = out / "use.hthr"
    source.write_text(header + lookup + "}\n")
    wire = source.with_suffix(".k1")
    check(source, wire=wire, arena_fuel=3_000_000_000)
    roots.append(PREFIX + "LP64::copied_count")
    slice_proof(source, wire, [*base, *roots], allow_partial=False, ref_fuel=250_000_000)
    rejected = record_infer.controls(out, proposals, False)
    wrong = {"wrong_input": ('b"n"', 'b"other"'), "wrong_record": ("head->", "tail->"),
             "wrong_width": ("unsigned(4,", "unsigned(8,"), "wrong_member": ("head->count", "head->next")}
    bad = ""
    for key, (old, new) in wrong.items():
        variant = lookup.replace("copied_count", key).replace(old, new)
        bad += variant.replace("resize(32)", "resize(64)") if key == "wrong_width" else variant
    errors = refuses(out / "wrong_read.hthr", header + bad + "}\n", list(wrong), marker="c_result")
    require(all("there is no instance" in e for e in errors), errors)
    for body, reason in [(b"head->next=tail; tail->count=n;", "one destination"),
                         (b"head->count=n; head->count++;", "distinct destination")]:
        try:
            record_infer.propose(read(change(body)), "lp64", PROPOSAL)
        except RuntimeError as exc:
            require(reason in str(exc), exc)
        else:
            raise RuntimeError(f"expected to reject contract inference for {body!r}")
    return len(rejected) + len(errors) + 2


def preserved(tmp):
    """Separate a preserved field from an overwritten field and a possible alias."""
    out = tmp / "keep"
    out.mkdir()
    before = read(change(b"head->next=tail;"))
    after = read(change(b"(head)->next=(tail);"))
    queries = record_infer.keep_paths(["head->count"])
    module, base = client(before, after, {"lp64": PROPOSAL}, queries_for=queries)
    (out / "comparison.hthr").write_text(module)
    p = record_infer.propose(before, "lp64", PROPOSAL, keep=queries)
    proposals = {"lp64": p}
    parts, roots, report = record_infer.proof(proposals, True, [])
    require(report["lp64"]["preserved"] == ["head->count"], report)
    require([g.split("::")[-1] for g in roots if "_keeps_" in g] == ["old_keeps_0", "new_keeps_0"], roots)
    source, wire = out / "contracts.hthr", out / "contracts.k1"
    source.write_text(parts[source.name])
    check(source, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    slice_proof(source, wire, [*base, *roots], allow_partial=False, ref_fuel=250_000_000)
    rejected = record_infer.protected_controls(out, proposals)
    alias = """import self::comparison;
import self::contracts;
import examples::c::tactic::untouched;

namespace C::Source::Records::Comparison::LP64 {
    theorem alias(a: Args): Named::Untouched(model, Old::Expanded::file, a, b"head", Inferred::fields(a), b"tail->next") {
        by c_untouched(old.signature_of(declared))
    }
}
"""
    refuses(out / "bad_alias.hthr", alias, "alias", "Path::At", marker="c_untouched")
    invalid = [["head->count", "head->count"], ["head->"], ['head->count"'], ["head.count"], ["head->a..b"]]
    for names in invalid:
        try:
            record_infer.keep_paths(names)
        except RuntimeError:
            continue
        raise RuntimeError(f"accepted malformed selector {names}")
    return len(rejected) + 1


def questions(tmp):
    """Resolve the same question against each revision. No compiler or editor required."""
    out = tmp / "questions"
    out.mkdir()
    first = read(change(b"head->count++;head->next=tail;"))
    second = read(change(b"head->next=tail;head->count++;"))
    module, roots = client(first, second, {"lp64": PROPOSAL}, selectors=True)
    (out / "comparison.hthr").write_text(module)
    p = record_infer.propose(first, "lp64", PROPOSAL)
    parts, names, summary = record_infer.proof({"lp64": p}, True, [])
    (out / "contracts.hthr").write_text(parts["contracts.hthr"])
    ctx = record_questions.Context.load("lp64", summary["lp64"], [])
    top = record_questions.header(False)
    good = top
    roots.extend(names)
    for i, q in enumerate(("head->count == old + 1", "head->next == tail")):
        body, goals = record_questions.buffer(q, i, [ctx], True)
        require(len(goals) == 2, goals)
        roots.extend(goals)
        good += body
    path, wire = out / "answers.hthr", out / "answers.k1"
    path.write_text(good)
    check(path, wire=wire, seconds=900, arena_fuel=3_000_000_000)
    slice_proof(path, wire, roots, allow_partial=False, ref_fuel=250_000_000)
    bad, names = top, []
    for i, q in enumerate(("head->count == old-1", "head->next == head", "head->next == 0",
                           "head->count == old+2", "head->next == old+1", "head->count == 4294967296")):
        body, _ = record_questions.buffer(q, i, [ctx], True)
        name = f"prediction{i}"
        names.append(name)
        bad += body.split("\n\n", 1)[0].replace("theorem resolve(", f"theorem {name}(") + "\n"
    errors = refuses(out / "wrong.hthr", bad, names, marker="c_predict")
    require(all("there is no instance" in e for e in errors), errors)
    return len(names)


def parameters(tmp):
    """Two record parameters have the same type. Only their names distinguish their roles."""
    code = """import self::nodes;
import examples::c::tactic::position;
import x86::Thread::View::{ View };

namespace C::Source::Records::Comparison::LP64 {
"""

    def goal(name, target, field, register):
        return f"""    theorem {name}(s: Store::Space, map: Object::Transfer::Layout(s), a: Args, v: View,
        args: Call::Input::Arguments(map, interface, a, Object::Target::{target}, v)):
        v.gpr.{register} = map.at(a.base(b"{field}"))
    {{
        by c_parameter(args)
    }}

"""

    good = [("first", "sysv", "head", "rdi"), ("second", "sysv", "tail", "rsi"),
            ("windows_first", "windows", "head", "rcx"), ("windows_second", "windows", "tail", "rdx")]
    path = tmp / "parameters.hthr"
    path.write_text(code + "".join(goal(*row) for row in good) + "}\n")
    wire = path.with_suffix(".k1")
    check(path, wire=wire, arena_fuel=3_000_000_000)
    slice_proof(path, wire, [PREFIX + "LP64::" + row[0] for row in good], allow_partial=False, ref_fuel=16_000_000)
    bad = [("swap", "sysv", "head", "rsi"), ("swap_win", "windows", "tail", "rcx"),
           ("abi", "windows", "head", "rdi"), ("scalar", "sysv", "n", "rdx"),
           ("missing", "sysv", "other", "rdi")]
    errors = refuses(tmp / "bad_parameters.hthr", code + "".join(goal(*row) for row in bad) + "}\n",
                     [row[0] for row in bad], marker="c_parameter")
    require(all("there is no instance" in e for e in errors), errors)
    return len(errors)


def clients(tmp):
    """Check separately imported claims, including a use of the first in the second."""
    out = tmp / "joined"
    out.mkdir()
    edit = change(b"head->count = n; (head)->next = (tail);")
    text, _ = client(read(SOURCE), read(edit), {"lp64": PROPOSAL}, selectors=True)
    (out / "comparison.hthr").write_text(text)
    first = out / "contract.inc"
    first.write_text((tmp / "members.hthr").read_text().replace("import self::nodes;\n", ""))
    second = out / "queries.inc"
    second.write_text("""import examples::c::tactic::select;
import std::core::option;
import std::data::list::list;
import std::data::bitvec::resize;

namespace C::Source::Records::Comparison::LP64 {
    fn expected(a: Args) → Questions {
        [
            (b"head->count", Init::Input::unsigned(4, a.words(b"n").resize(32))),
            (b"head->next", Init::Input::pointer(b"Node", Some(a.base(b"tail"))))
        ]
    }

    theorem queries(a: Args): Projects(model, New::Expanded::file, a, changes(a), expected(a)) {
        by c_fields(new.signature_of(declared))
    }

    theorem read_both(a: Args, s: Store::Space, m: Store::Pointers::Heap,
        h: Established(model, New::Expanded::file, a, changes(a), s, m)):
        Each(expected(a), Member(model, New::Expanded::file, a, h.out))
    {
        Projects::read(queries(a), h)
    }
}
""")
    cli = argparse.ArgumentParser()
    record_client.options(cli)
    roots = [PREFIX + "LP64::" + goal for goal in ("checked_fields", "read_both")]
    args = cli.parse_args(["--client", str(first), "--client", str(second), "--prove", roots[0], "--prove", roots[1]])
    claims = record_client.read(args)
    modules, selected = claims.proof([])
    require(selected == roots and len(modules) == 2, modules)
    for name, code in modules.items():
        (out / name).write_text(code)
    source = out / "client.hthr"
    wire = source.with_suffix(".k1")
    check(source, wire=wire, arena_fuel=3_000_000_000)
    # A real, checked dependency is present in this file. It must
    # still be rejected when requested as a local client result.
    foreign = PREFIX + "LP64::loads"
    slice_proof(source, wire, [*roots, foreign], allow_partial=False, ref_fuel=250_000_000)
    require(claims.report(out, modules, selected)["roots"] == roots, roots)
    try:
        claims.report(out, modules, [*selected, foreign])
    except RuntimeError as exc:
        require("expected client declarations" in str(exc) and foreign in str(exc), str(exc))
    else:
        raise RuntimeError("accepted an imported declaration as a client result")
    wrong = modules["client.hthr"].replace('b"Node"', 'b"void"')
    errors = refuses(out / "bad_fields.hthr", wrong.split("    theorem read_both")[0] + "}\n", "queries",
                     marker="c_fields")
    require("there is no instance" in errors[0], errors)
    return 1 + bad_placements(out)


def contracts(tmp):
    text = """import examples::c::record::request;
import examples::c::tactic::contract;
import examples::c::tactic::avoid;
import std::core::option;
import std::data::list::list;
import x86::Thread::Ranges;
import x86::Thread::Pieces;
import x86::Thread::View::{ View };

namespace C::Source::Records::BadContracts {
    fn repeated(a: Args) → Changes {
        let p := a.base(b"p");
        let set := Store::Writes::FieldChange::store(Store::Writes::word(p, 4, 7));
        [set, set]
    }

    theorem duplicate(model: DataModel, file: Text, a: Args,
        parsed: load(model, file, a) = Some(steps(repeated(a)))):
        Contract(model, file, a, repeated(a))
    {
        by c_contract(parsed)
    }

    theorem count(a: Args, x: BitVec(32)):
        Store::Writes::Misses(Store::offset(a.base(b"p"), 4), 4, outputs(Request::changes(4, a, x)))
    {
        by c_misses
    }

    theorem before(a: Args, x: BitVec(64)):
        Store::Writes::Misses(Store::offset(a.base(b"p"), 3), 4, outputs(Request::changes(8, a, x)))
    {
        by c_misses
    }

    theorem windows(v: View):
        Object::Effect::Avoid(Request::ranges(Object::Target::windows, v),
            Range::mk(Object::Target::windows.first(v) + bv(4, 64), 4))
    {
        by c_avoid
    }

    theorem past(v: View):
        Object::Effect::Avoid(Request::ranges(Object::Target::sysv, v),
            Range::mk(Object::Target::sysv.first(v) + bv(4, 64), 5))
    {
        by c_avoid
    }
}
"""
    names = ["duplicate", "count", "before", "windows", "past"]
    errors = refuses(tmp / "bad_contracts.hthr", text, names, marker="c_contract")
    hints = (["the contract names overlapping fields"] + ["may intersect a changed field"] * 2
             + ["a writable range may overlap"] * 2)
    for hint, error in zip(hints, errors, strict=True):
        require(hint in error, error)
    return len(names)


def exercise(tmp):
    edit = change(b"head->count = n; (head)->next = (tail);")
    positive = proof(SOURCE, edit)
    path = tmp / "nodes.hthr"
    path.write_text(positive)
    check(path)
    # Distinguish an impossible exchange from a different list of actions.
    cases = [
        ("alias", change(b"head->count=0; tail->count++;"), change(b"tail->count++; head->count=0;"),
         "possibly overlapping"),
        ("overwrite", change(b"head->count=n; head->count++;"), change(b"head->count++; head->count=n;"),
         "possibly overlapping"),
        ("pointer", SOURCE, edit.replace(b"(tail)", b"(head)"), "there is no instance"),
        ("adjust", change(b"head->count++;"), change(b"head->count--;"), "there is no instance"),
        ("drop", SOURCE, change(b"head->next=tail;"), "there is no instance"),
    ]
    for goal, a, b, expected in cases:
        code = proof(a, b).split("    fn revision", 1)[0].replace("theorem same(", f"theorem {goal}(")
        errors = refuses(tmp / f"{goal}.hthr", code + "}\n}\n", goal, marker="c_reorder")
        require(expected in errors[0], errors)

    invalid = [
        ("name", b"head->next=tail; head->missing=n;", 2),
        ("argument", b"head->count=other;", 1),
        ("operand", b"head->next=n;", 1),
        ("arithmetic", b"head->count=n; tail->next++;", 2),
    ]
    for goal, statements, position in invalid:
        code = proof(SOURCE, change(statements)).split("    fn old", 1)[0]
        code += f"""    theorem {goal}(w: Words): Bool::IsTrue(plan(interface, New::statements, w).is_some()) {{
        by c_record_body(w)
    }}
}}
}}
"""
        errors = refuses(tmp / f"{goal}.hthr", code, goal, marker="c_record_body")
        require(f"assignment {position}" in errors[0], errors)
    return (len(cases) + len(invalid) + schedule(tmp) + linkage(tmp) + effects(tmp)
            + contracts(tmp) + members(tmp) + clients(tmp) + parameters(tmp) + inference(tmp) + preserved(tmp) + questions(tmp)
            + record_chain_checks.exercise(tmp, SOURCE, PROPOSAL) + record_chain_checks.questions(tmp))
