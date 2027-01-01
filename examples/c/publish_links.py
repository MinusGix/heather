#!/usr/bin/env python3
"""Check uv_queue_work before and after the uv_once call, to entry at uv_mutex_lock."""

from check import literal
from field_checks import refuses
from k1 import require
from pool_links import PoolFunction
import publish_assembly as asm
import submit_inputs
import submit_links
import submit_source


def sites(rows):
    out = submit_links.sites(rows)
    for side, row in rows.items():
        p = asm.parts(row)
        out[side]["publish"] = dict(reached=sorted(p["offsets"]), **asm.targets(row, p))
    return out


def alter(data, i, mask=1):
    word = bytearray.fromhex(data)
    word[i] ^= mask
    return literal(word)


def controls(folder, name, build, rows):
    parts = [asm.IMPORTS, "import self::linked;\n"]
    tests = {}
    for side, row in rows.items():
        p = asm.parts(row)
        info = asm.targets(row, p)
        parts.append(f"namespace C::Object::Submit::Observed::{name}::{side} {{")

        def bad(key, claim, term, reason, *, table=False):
            title = f"bad_{side}_{key}"
            tests[title] = [reason] + (["K1 rejected declaration"] if table else [])
            parts.append(f"    theorem {title}: {claim} {{ {term} }}")

        # Compare each altered instruction to the exact original bytes.
        def change(label, old, new):
            candidates = [(z, asm.normalize(z)) for z in row["lines"] if z["offset"] in p["offsets"]]
            found = [(z, x) for z, x in candidates if old in x]
            require(len(found) == 1, f"ambiguous change to {label}")
            z, x = found[0]
            raw = literal(bytes.fromhex(z["bytes"]))
            bad(label, f"Lift::candidate(features, {raw}).get(Triv).instr = {x.replace(old, new, 1)}",
                "Refl()", "`Refl()` proves an equality only when both sides compute to the same value")

        off = 136 if p["first"]["win"] else 88
        for label, shift in [("owner", 16), ("work", 0)]:
            change(label, f", {off + shift}), ", f", {off + shift + 8}), ")
        if p["method"] == "immediate":
            change("completion", f", {off + 8}), ", f", {off}), ")
            change("node", f", {off + 24})))", f", {off + 16})))")
            bad("work_ref", 'Reloc::InText(body, middle.work, b"uv__queue_done", next.worker)',
                'by c_text(b"uv__queue_done")', "`c_text` refuses this: no such local function here", table=True)
        else:
            change("lane", "Half::low", "Half::high")
            change("source", "Xmm::x0, Xmm::x1)", "Xmm::x0, Xmm::x0)")
            change("fused", "Alignment::unaligned", "Alignment::aligned")
            change("load", "Xmm::x0.reg(), GprMem::mem", "Xmm::x1.reg(), GprMem::mem")
            x = info["constant"]

            def slot(label, reason, *, ref="access", constant="data", fix="adjustment", off="next.worker",
                     table=False):
                bad(label, f'Reloc::LinkedConstant(body, middle.work, b"uv__queue_work", {constant}, '
                    f'{ref}, {off}, {fix})', 'by c_constant(b"uv__queue_work")',
                    "`c_constant` refuses this: " + reason, table=table)

            index, mask = (11, 16) if p["first"]["win"] else (8, 1)
            for label, field, value in [
                ("site", "site", "adjustment.site + 1"),
                ("linked", "bytes", alter(x["bytes"], 0)),
                ("relocation", "record", alter(x["record"], index, mask)),
            ]:
                slot(label, "wrong linked pointer or base relocation", fix=f"adjustment with {{ {field} = {value} }}")
            slot("patch", "load misses the constant section slot", ref="access with { at = access.at + 1 }")
            slot("section", "wrong absolute relocation in constant data",
                 constant="data with { section = body.r.section }", table=True)
            slot("addend", "wrong absolute relocation in constant data", off="next.completion", table=True)
        bad("done_ref", 'Reloc::InText(body, middle.done, b"uv__queue_work", next.completion)',
            'by c_text(b"uv__queue_work")', "`c_text` refuses this: no such local function here", table=True)
        bad("mutex", 'Reloc::InBss(body, middle.mutex, b"once", next.mutex, 0, next.ref)',
            'by c_bss(b"once")', "`c_bss` refuses this: wrong static object or section", table=True)
        bad("lock", 'Reloc::Named(body, site.part(), middle.lock, b"uv_mutex_unlock")',
            'by c_call(b"uv_mutex_unlock")', "`c_call` refuses this: wrong imported call name", table=True)
        parts.append("}")
    errors = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", list(tests), marker="Refl()")
    for (key, allowed), message in zip(tests.items(), errors, strict=True):
        require(message in allowed, f"unexpected failure at {key} {message}")
    print("  rejected", len(tests), "changes to handler stores, fixups and calls", flush=True)
    return list(tests)


def path_roots(name, rows):
    roots = submit_links.path_roots(name, rows)
    for side, row in rows.items():
        if asm.parts(row)["vector"] is not None:
            roots.append(f"C::Object::Submit::Observed::{name}::{side}::vector_path")
        roots.append(f"C::Object::Submit::Observed::{name}::{side}::publish_path")
    return roots


publish = PoolFunction("uv_queue_work", "submit", submit_inputs.collect, submit_source.propose,
                       asm, controls, binding="external", sites=sites, path_roots=path_roots)


if __name__ == "__main__":
    publish.main(__doc__)
