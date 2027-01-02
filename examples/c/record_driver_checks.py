"""Require a diagnostic on the right theorem for each changed site and body."""

from dataclasses import replace

from check import literal
from field_checks import refuses
from k1 import require
from record_caller_proof import HEADER as CALLER
from record_link_proof import routine
from record_proof import PREFIX, symbol
from record_text import declarations
from spelling import propose, quote

HEADER = """import self::chain;
import self::pairs;
import examples::c::tactic::placed;
import examples::c::decode::block;
import std::data::list::list;
import x86::Thread::Path;
import x86::Thread::Placed;"""


def mutations(data):
    """Alter the scanned caller without going through the host pattern filter."""
    scan = propose(data)
    raw = [t for t, _ in scan.parts]
    _, functions = declarations(scan)
    proto = len(raw) - len(functions) + 1
    start = len(raw) - raw[::-1].index(b"{")
    split = raw.index(b";", start) + 1
    pre, first, second = raw[:start], raw[start:split], raw[split:-1]
    yield "order", pre + second + first + [b"}"]
    yield "dropped", pre + first + [b"}"]
    yield "twice", pre + first + first + [b"}"]
    yield "extra", raw + [b";"]
    yield "brace", raw[:-1]
    yield "prototype", raw[:proto] + [raw[split]] + raw[proto + 1:]
    yield "signature", raw[:start - 2] + [b",", b"int", b"z"] + raw[start - 2:]
    flip = first.copy()
    flip[2], flip[4] = flip[4], flip[2]
    yield "arguments", pre + flip + second + [b"}"]
    redirect = second.copy()
    redirect[2] = first[2]
    yield "redirect", pre + first + redirect + [b"}"]


def caller(out, data, plans):
    cases = ["import self::caller;", CALLER]
    names = []
    p = next(iter(plans.values()))
    src = symbol(p.first.root)
    dst = symbol(p.second.root)
    for case, tokens in mutations(data):
        raw = b" ".join(tokens)
        name = "changed_" + case
        names.append(name)
        cases.append(f"""namespace {PREFIX}Outer::{case.title()} {{
    fn Expanded::file → Text {{ {quote(raw)} }}

{propose(raw).declarations("file", codes=True)}

    theorem {name}: Forward::Route(Expanded::file, label, First::decls, Second::decls, {src}, {dst}) {{
        by c_route(First::checked, Second::checked, scanned)
    }}
}}""")
    diagnostic = "different declarations, argument lists or call order in the caller"
    found = refuses(out / "bad_caller.hthr", "\n\n".join(cases) + "\n", names, marker="by c_route")
    require(all(diagnostic in x for x in found), found)
    print(f"  rejected {len(names)} altered caller files")
    return len(names)


def bindings(out, plans):
    tests = ["import self::caller;", CALLER]
    names = []
    expected = []
    for m, p in plans.items():
        name = "unrelated_" + m
        names.append(name)
        f, g = f"First::{m.upper()}", f"Second::{m.upper()}"
        tests.append(f"""namespace {p.name} {{
    theorem {name}({p.bind}, same: {p.same}):
        Forward::Calls({f}::model, Outer::Expanded::file, Outer::label,
            first({p.first.args}), second({p.use}))
    {{
        by c_calls(Outer::route, chain({p.use}, same),
            {f}::old, {g}::old, {f}::declared, {g}::declared,
            by c_relabel(Outer::label, {f}::closed, {f}::declared))
    }}
}}""")
        expected.append("use the forwarded argument environment")
        name = "collision_" + m
        names.append(name)
        root = symbol(p.first.root)
        tests.append(f"""namespace {p.name} {{
    theorem {name}: Forward::rename(First::decls, {root}).resolve({f}::model) =
        Some(Forward::outer({f}::interface, {root}))
    {{
        by c_relabel({root}, {f}::closed, {f}::declared)
    }}
}}""")
        expected.append("function name conflicts with a parameter")
    found = refuses(out / "bad_bindings.hthr", "\n\n".join(tests) + "\n", names, marker="by c_calls")
    require(all(want in msg for want, msg in zip(expected, found, strict=True)), found)
    print(f"  rejected {len(names)} independent argument environments or conflicting names")
    return len(names)


def rejected(out, plans, items):
    groups = []
    for model, i, image, call, left, right in items:
        lines, names, errors = [], [], []
        tag = "Wrong" + str(i)
        lines.append(f"namespace {plans[model].name}::{tag} {{")
        lines.append(routine("orig", call))

        def claim(key, where, text, message):
            name = key + str(i)
            names.append(name)
            errors.append(message)
            lines.append(f"""    theorem {name}: Object::TwoCalls::Placed({where},
        {text}, {call.entry}, bin{left}.body(), bin{right}.body()) {{
        by c_placed({where}_decoded)
    }}""")

        for key, address, role in [
            ("call", call.entry + call.first.next - 4, "caller"),
            ("jump", call.entry + call.last.next - 4, "caller"),
            ("begin", call.first.dest, "first callee"),
            ("end", call.last.dest, "second callee"),
        ]:
            raw = bytearray.fromhex(image["text"])
            raw[address - image["start"]] ^= 1
            text = f'Object::Fragment::mk({image["start"]}, {literal(raw)})'
            claim(key, "orig", text, f"{role} does not match text")

        for field, why in [("first", "call"), ("last", "tail jump")]:
            e = getattr(call, field)
            changed = replace(call, **{field: replace(e, dest=e.dest + 1)})
            where = "wrong_" + field
            lines.append(routine(where, changed))
            text = f'Object::Fragment::mk({image["start"]}, {literal(bytes.fromhex(image["text"]))})'
            claim(field, where, text, f"wrong address for the {why}")
        lines.append("}")
        groups.append((lines, names, errors))

    # Stay below the CLI's 100-error display limit.
    total = 0
    for i in range(0, len(groups), 15):
        batch = groups[i:i + 15]
        code, goals, expected = [[x for xs in col for x in xs] for col in zip(*batch)]
        actual = refuses(out / f"bad_text{i}.hthr", "\n\n".join([HEADER] + code) + "\n",
                         goals, marker="by c_placed")
        for goal, found, reason in zip(goals, actual, expected, strict=True):
            require(reason in found, f"{goal} should fail with {reason!r}, got {found!r}")
        total += len(goals)
    print(f"  rejected {total} changed transfers, destinations and callee bodies")
    return total
