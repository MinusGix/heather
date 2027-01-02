"""Require a diagnostic on the right theorem for each changed site and body."""

from dataclasses import replace

from check import literal
from field_checks import refuses
from k1 import require
from record_link_proof import routine

HEADER = """import self::chain;
import examples::c::tactic::placed;
import examples::c::decode::block;
import std::data::list::list;
import x86::Thread::Path;
import x86::Thread::Placed;"""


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
