#!/usr/bin/env python3
"""Check calls, branches and both return outcomes in the linked uv_queue_work."""

import re

from check import literal
from field_checks import refuses
import finish_assembly as asm
from k1 import require
from pool_links import PoolFunction
import post_inputs
import post_links
import post_source


def sites(rows):
    out = post_links.sites(rows)
    for side, row in rows.items():
        p = asm.parts(row)
        offsets = asm.insert.through(p["prev"]) | p["offsets"]
        unused = [z for z in row["lines"] if z["offset"] not in offsets]
        require(all(asm.normalize(z) == "Instr::move(Move::nop)" for z in unused), "unexpected extra code")
        paths = {key: [z["offset"] for z in p[key]] for key in ("signal", "quiet", "sent", "fast", "slow")}
        out[side]["exit"] = dict(reached=sorted(p["offsets"]), arguments=asm.arguments(row, p), paths=paths,
                                 padding=[z["offset"] for z in unused], covered=len(offsets))
    return out


def different(z):
    x = asm.normalize(z)
    op = z["hint"].split()[0]
    if "nop" in z["hint"]:
        return "Asm::ret"
    if op == "call":
        return "Asm::call(bv(0, 64))"
    if op in ("jmp", "ret"):
        return "Asm::jmp(bv(0, 64))"
    if op == "xor":
        return x.replace("Size::b32", "Size::b64")
    return re.sub(r"Gpr::[a-z0-9]+", "Gpr::rdx", x, count=1)


def controls(folder, name, build, rows):
    parts = [asm.IMPORTS, "import self::linked;\n"]
    tests = {}
    for side, row in rows.items():
        p = asm.parts(row)
        parts.append(f"namespace C::Object::Submit::Observed::{name}::{side} {{")

        def bad(key, claim, term, cause):
            title = f"wrong_{side}_{key}"
            require(title not in tests, f"duplicate check {title}")
            tests[title] = cause
            parts.append(f"    theorem {title}: {claim} {{ {term} }}")

        for z in row["lines"]:
            if z["offset"] in p["offsets"] or "nop" in z["hint"]:
                raw = literal(bytes.fromhex(z["bytes"]))
                instr = different(z)
                require(instr != asm.normalize(z), "unchanged instruction")
                bad("at_" + str(z["offset"]), f"Lift::candidate(features, {raw}).get(Triv).instr = {instr}",
                    "Refl()", "Refl()")
        for key in ("signal", "quiet", "sent"):
            # Rewrite with the name already checked at this exact
            # call site. Failure must be the unequal string itself.
            bad(key, f'Reloc::undefined(pool.entry.body.abi, pool.entry.body.file, pool.entry.body.r, '
                f'leave.{key}.edge.symbol) = Some(b"uv_mutex_lock")',
                f"rw(exit.{key}.named.call.reference.name); Refl()", "`Refl()` proves an equality")
        # Keep the bytes and call destination intact. Pass the saved
        # mutex in place of the condition variable at the signal.
        title = f"wrong_{side}_arg"
        tests[title] = "wrong pointer argument"
        parts.append("    fn swapped → Work::Unary { Work::Unary::mk(leave.signal.edge, Work::Argument::retained) }")
        parts.append(asm.call("signal", "edit.wake").replace("theorem signal:", f"theorem {title}:")
                     .replace("leave.signal", "swapped"))
        parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", list(tests))
    for (name, expected), message in zip(tests.items(), errors, strict=True):
        require(expected in message, f"unexpected rejection at {name} {message}")
    print("  rejected", len(tests), "changes to calls, arguments and return paths", flush=True)
    return list(tests)


def path_roots(name, rows):
    roots = post_links.path_roots(name, rows)
    for side, row in rows.items():
        p = asm.parts(row)
        steps = ["signal", "quiet", "sent", "fast"]
        if p["fast"] != p["slow"]:
            steps.append("slow")
        roots.extend(f"C::Object::Submit::Observed::{name}::{side}::{step}_path" for step in steps)
    return roots


finish = PoolFunction("uv_queue_work", "post", post_inputs.collect, post_source.propose,
                      asm, controls, binding="external", sites=sites, path_roots=path_roots)


if __name__ == "__main__":
    finish.main(__doc__)
