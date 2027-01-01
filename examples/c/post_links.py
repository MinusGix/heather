#!/usr/bin/env python3
"""Check the compiled uv_queue_work through the conditional wake-up decision."""

from check import literal
from field_checks import refuses
from k1 import require
from pool_links import PoolFunction
import post_assembly as asm
import post_inputs
import post_source
import publish_links


def sites(rows):
    out = publish_links.sites(rows)
    for side, row in rows.items():
        p = asm.parts(row)
        out[side]["insert"] = dict(reached=sorted(p["offsets"]), **asm.targets(row, p))
    return out


def different(x):
    """Alter one important operand in each proposed instruction."""
    for old, new in (("Cond::equal", "Cond::notEqual"), ("Cond::notEqual", "Cond::equal"),
                     ("bv(0, 32)", "bv(1, 32)"), ("Gpr::rax", "Gpr::rdx"), ("Size::b64", "Size::b32")):
        if old in x:
            return x.replace(old, new, 1)
    raise ValueError(f"no edit for {x}")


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
            if z["offset"] in p["offsets"]:
                raw = literal(bytes.fromhex(z["bytes"]))
                instr = different(asm.normalize(z))
                bad("at_" + str(z["offset"]), f"Lift::candidate(features, {raw}).get(Triv).instr = {instr}",
                    "Refl()", "Refl()")
        # Keep the bytes and all symbols. Alter just a member,
        # an object's identity or the particular relocation being used.
        for key, which, target, obj, member, ref in [
            ("head", "pool", "wq", "head", 8, "base"),
            ("old", "get", "wq", "head", 0, "load"),
            ("new", "set", "wq", "head", 8, "load"),
            ("read", "idle", "idle_threads", "idle", 0, "store"),
        ]:
            reason = "wrong field, symbol, offset or section placement"
            if key == "read":
                # A direct COFF symbol for wq fails the object check.
                # A common .bss section symbol gets as far as the field.
                data = asm.targets(row, p)
                if data["put"]["symbol"] != data["idle"]["symbol"]:
                    reason = "wrong static object or section"
            bad(key, f'Reloc::InBss(body, edit.{which}, b"{target}", pool.{obj}, {member}, pool.{ref})',
                f'by c_bss(b"{target}")', reason)
        bad("counter", 'pool.idle.name(pool.entry.body, pool.count.symbol, 0) = Some(b"nthreads")',
            "rw(decision.idle.item); Refl()", "`Refl()` proves an equality")
        parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", list(tests))
    for (name, expected), message in zip(tests.items(), errors, strict=True):
        require(expected in message, f"unexpected rejection at {name} {message}")
    print("  rejected", len(tests), "changes to stores, loads, branches and static references", flush=True)
    return list(tests)


def path_roots(name, rows):
    roots = publish_links.path_roots(name, rows)
    return roots + [f"C::Object::Submit::Observed::{name}::{side}::{step}_path"
                    for side in rows for step in ("insert", "branch")]


insert = PoolFunction("uv_queue_work", "post", post_inputs.collect, post_source.propose,
                      asm, controls, binding="external", sites=sites, path_roots=path_roots)


if __name__ == "__main__":
    insert.main(__doc__)
