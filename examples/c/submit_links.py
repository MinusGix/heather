#!/usr/bin/env python3
"""Check both paths of the linked uv_queue_work up to rejection or uv_once."""

from check import literal
from field_checks import refuses
from k1 import require
from pool_links import PoolFunction
from read import sha256
import submit_assembly as asm
import submit_inputs
import submit_source


def sites(rows):
    out = {}
    for side, row in rows.items():
        p = asm.parts(row)
        link = row["linked"]
        out[side] = dict(image=link["sha256"], mapping=link["map_sha256"], entry=link["address"],
                         object=row["object_sha256"], start=row["start"], length=row["length"],
                         body=sha256(bytes.fromhex(link["bytes"])), instructions=len(row["lines"]),
                         relocations=len(row["relocation"]["fields"]), reached=sorted(p["offsets"]),
                         features=row["features"], **asm.targets(row, p))
    return out


def controls(folder, name, build, rows):
    parts = [asm.IMPORTS, "import self::linked;\n"]
    names = []
    for side, row in rows.items():
        p = asm.parts(row)
        parts.append(f"namespace C::Object::Submit::Observed::{name}::{side} {{")
        instructions = [(z, asm.normalize(z)) for z in row["lines"] if z["offset"] in p["offsets"]]
        tag = "bv(7, 32)"
        magnitude = 4071 if p["win"] else 22
        error = f"2^32 - {magnitude}"
        changes = [
            ("null", "Asm::test(Size::b64, ", "Gpr::r8" if p["win"] else "Gpr::rdx", "Gpr::rax"),
            ("branch", "Asm::jcc(", "Cond::equal", "Cond::notEqual"),
            ("tag", tag, tag, "bv(6, 32)"),
            ("count", "Lock::unlocked, Asm::after(", ", 32)", ", 36)"),
            ("worker", f", {120 if p['win'] else 72}), ", "Asm::store(Size::b64", "Asm::store(Size::b32"),
            ("after", f", {128 if p['win'] else 80}), ", "Asm::store(Size::b64", "Asm::store(Size::b32"),
            ("invalid", error, error, f"2^32 - {magnitude - 1}"),
        ]
        if p["win"]:
            changes.append(("clear", "bv(0, 64)", "bv(0, 64)", "bv(1, 64)"))
        for label, marker, old, new in changes:
            match = [(z, term) for z, term in instructions if marker in term and old in term]
            require(len(match) == 1, f"expected one {label} instruction, found {len(match)}")
            z, term = match[0]
            raw = literal(bytes.fromhex(z["bytes"]))
            bad = f"bad_{side}_{label}"
            names.append(bad)
            parts.append(f"    theorem {bad}: Lift::candidate(features, {raw}).get(Triv).instr = "
                         f"{term.replace(old, new, 1)} {{ Refl() }}")

        def wrong(label, claim, proof):
            bad = f"bad_{side}_{label}"
            names.append(bad)
            parts.append(f"    theorem {bad}: {claim} {{ by {proof} }}")

        # Keep all instruction bytes fixed. Vary the expected symbol,
        # section placement, relocation site and relative address.
        for label, g, ref, r, symbol in [
            ("object", "site.once", "site.ref", "prefix.guard", "mutex"),
            ("placement", "site.once with { origin = site.once.origin + bv(8, 64) }", "site.ref", "prefix.guard", "once"),
            ("field", "site.once", "site.ref with { at = site.ref.at + 1 }", "prefix.guard", "once"),
            ("rip", "site.once", "site.ref", "prefix.guard with { disp = prefix.guard.disp + bv(1, 64) }", "once"),
        ]:
            wrong(label, f'Reloc::InBss(body, {r}, b"{symbol}", {g}, 0, {ref})', f'c_bss(b"{symbol}")')
        wrong("init", 'Reloc::InText(body, prefix.init, b"uv__queue_work", site.init)', 'c_text(b"uv__queue_work")')
        wrong("next", 'Reloc::InText(body, prefix.init with { size = 6 }, b"init_once", site.init)',
              'c_text(b"init_once")')
        wrong("call", 'Reloc::Named(body, site.part(), prefix.once, b"uv_mutex_lock")', 'c_call(b"uv_mutex_lock")')
        parts.append("}")
    diagnostics = refuses(folder / "negative.hthr", "\n".join(parts) + "\n", names, marker="c_bss")
    # Large symbol lookups can finish in the kernel. The positive
    # certificate checked these exact references with the right name.
    lookups = {
        "object": "`c_bss` refuses this: wrong static object or section",
        "init": "`c_text` refuses this: no such local function here",
        "call": "`c_call` refuses this: wrong imported call name",
    }
    expected = {
        "placement": "`c_bss` refuses this: wrong field, symbol, offset or section placement",
        "field": "`c_bss` refuses this: wrong field, symbol, offset or section placement",
        "rip": "`c_bss` refuses this: address misses the static object",
        "next": "`c_text` refuses this: address misses the function entry",
    }
    equality = "`Refl()` proves an equality only when both sides compute to the same value"
    for check, reason in zip(names, diagnostics, strict=True):
        label = check.rsplit("_", 1)[-1]
        if label in lookups:
            ok = reason in (lookups[label], "K1 rejected declaration")
        else:
            ok = reason == expected.get(label, equality)
        require(ok, f"unexpected failure at {check} {reason}")
    print("  rejected", len(names), "changes to instructions and symbol references", flush=True)
    return names


def path_roots(name, rows):
    roots = []
    for side, row in rows.items():
        steps = ["once_call", "start_path"]
        if asm.parts(row)["win"]:
            steps.append("reject_path")
        roots.extend(f"C::Object::Submit::Observed::{name}::{side}::{step}" for step in steps)
    return roots


submission = PoolFunction("uv_queue_work", "submit", submit_inputs.collect, submit_source.propose,
                          asm, controls, binding="external", sites=sites, path_roots=path_roots)


if __name__ == "__main__":
    submission.main(__doc__)
