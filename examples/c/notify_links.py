#!/usr/bin/env python3
"""Link the parsed completion to both local symbols in each pair of executables."""

from check import literal
from field_checks import refuses
from k1 import require
from pool_links import PoolFunction
import notify_assembly as asm
import notify_inputs
import notify_source


def controls(folder, name, build, rows):
    pieces = [asm.IMPORTS, """import examples::c::tactic::completion;
import self::notify;
import self::linked;
"""]
    names = []
    for side, row in rows.items():
        pieces.append(f"namespace C::Object::Notify::Observed::{name}::{side} {{")
        lines = [(z, asm.normalize(z)) for z in row["lines"]]
        t = "Target::" + row["abi"]
        other = "Target::windows" if t == "Target::sysv" else "Target::sysv"
        src = f"Source::Notify::Observed::{build}"
        for key, needle, edit in [
            ("root", "bv(24, 64).neg()", "bv(16, 64).neg()"),
            ("count", "Asm::after(Gpr::rax, 32)", "Asm::after(Gpr::rax, 36)"),
            ("function", "bv(8, 64).neg()", "bv(16, 64).neg()"),
            ("branch", "Cond::equal", "Cond::notEqual"),
            ("jump", "Gpr::rax))))", "Gpr::rdx))))"),
            ("back", "Asm::ret", "Asm::jmp(bv(8, 64))"),
        ]:
            matches = [(z, line) for z, line in lines if needle in line and (key != "jump" or "jmpIndirect" in line)]
            require(len(matches) == 1, f"ambiguous instruction for {key}")
            z, line = matches[0]
            raw = literal(bytes.fromhex(z["bytes"]))
            changed = line.replace(needle, edit)
            goal = f"bad_{side}_{key}"
            names.append(goal)
            pieces.append(f"    theorem {goal}: Lift::candidate([], {raw}).get(Triv).instr = {changed} {{ Refl() }}")
        # Let the path checker see a different instruction. Keep the
        # branch, memory and status intact but adjust the argument by
        # one word too little, in either the LEA or the ADD.
        distance = 88 if row["abi"] == "sysv" else 136
        before = f"bv({distance}, 64).neg()"
        code = ",\n        ".join(f'AsmLine::mk({literal(bytes.fromhex(z["bytes"]))}, {term})' for z, term in lines)
        require(code.count(before) == 1, "ambiguous request adjustment")
        goal = f"bad_{side}_request"
        names.append(goal)
        pieces.append(f"""
    fn shifted → Code {{ [
        {code.replace(before, f"bv({distance - 8}, 64).neg()")},
    ] }}
    theorem {goal}: Leads({t}, shifted) {{
        λ own pc v a us => by c_notify(a)
    }}""")
        # Even granting a decode of a different body would not establish
        # the binding obligations. Exercise those checks separately.
        for key, change in [("abi", "abi = " + other), ("static", "r = body.r with { binding = Binding::external }"),
                            ("middle", "r = body.r with { skip = 1 }")]:
            goal = f"bad_{side}_{key}"
            bad = "edited_" + key
            names.append(goal)
            pieces.append(f"""
    fn {bad} → Reloc::Body {{ body with {{ {change} }} }}
    theorem {goal}(d: {bad}.Of(b"uv__queue_done")): Checked({src}::source, {t}, {bad}) {{
        by c_completion({src}::parsed, d, path, exact)
    }}""")
        pieces.append("}")
    refuses(folder / "negative.hthr", "\n".join(pieces) + "\n", names,
            "the completion uses another ABI", "expected a local completion handler", "the body omits its entry",
            "wrong request pointer")
    print("  rejected", len(names), "changes to entry, ABI and instructions", flush=True)
    return names


def path_roots(name, rows):
    return [f"C::Object::Notify::Observed::{name}::{side}::steps" for side in rows]


completion = PoolFunction("uv__queue_done", "notify", notify_inputs.collect, notify_source.propose, asm, controls,
                          path_roots=path_roots)


if __name__ == "__main__":
    completion.main(__doc__)
