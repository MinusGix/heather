#!/usr/bin/env python3
"""Link the parsed uv_queue_work worker to the local callback in both executables."""

from check import literal
from field_checks import refuses
from k1 import require
from pool_links import PoolFunction
import submit_inputs
import submit_source
import worker_assembly as asm


def controls(folder, name, build, rows):
    pieces = [asm.IMPORTS, "import self::linked;\n"]
    names = []
    for side, row in rows.items():
        pieces.append(f"namespace C::Object::Submit::Observed::{name}::{side} {{")
        lines = [(z, asm.normalize(z)) for z in row["lines"]]
        t = "Target::" + row["abi"]
        other = "Target::windows" if t == "Target::sysv" else "Target::sysv"
        fields = 88 if t == "Target::sysv" else 136
        for key, needle, change in [
            ("member", f"bv({fields}, 64).neg()", f"bv({fields - 8}, 64).neg()"),
            ("slot", "bv(16, 64).neg()", "bv(8, 64).neg()"),
            ("target", "Gpr::rax", "Gpr::rdx"),
            ("argument", "Gpr::rdi" if fields == 88 else "Gpr::rcx", "Gpr::rbx"),
        ]:
            edits = [(z, line) for z, line in lines if needle in line and (key != "target" or "jmpIndirect" in line)]
            require(edits and (len(edits) == 1 or key == "argument"), f"unexpected worker instruction for {key}")
            z, line = edits[-1]
            raw = literal(bytes.fromhex(z["bytes"]))
            changed = line.replace(needle, change)
            goal = f"bad_{side}_{key}"
            names.append(goal)
            pieces.append(f"    theorem {goal}: Lift::candidate([], {raw}).get(Triv).instr = {changed} {{ Refl() }}")

        # Hold all decoded bytes fixed. Change just the expected parent,
        # leaving the load and transfer obligations unchanged.
        goal = f"bad_{side}_parent"
        names.append(goal)
        pieces.append(f"    fn wrong → Indirect::Shape {{ Indirect::Shape::mk({fields - 8}, 16) }}")
        pieces.append(asm.steps(row, goal, "wrong"))
        for key, change in [("abi", "abi = " + other), ("static", "r = body.r with { binding = Binding::external }"),
                            ("skip", "r = body.r with { skip = 1 }")]:
            goal = f"bad_{side}_{key}"
            bad = "edited_" + key
            names.append(goal)
            pieces.append(f"""
    fn {bad} → Reloc::Body {{ body with {{ {change} }} }}
    theorem {goal}(d: {bad}.Of(b"uv__queue_work")): Indirect::Local(b"uv__queue_work", {t}, shape({t}), {bad}) {{
        by c_indirect(d, path, exact)
    }}""")
        pieces.append("}")
    refuses(folder / "negative.hthr", "\n".join(pieces) + "\n", names, "the tail call uses another ABI",
            "expected a local function", "the body omits its entry", "wrong enclosing argument", marker="c_jump")
    print("  rejected", len(names), "changes to the entry, ABI, instructions and parent", flush=True)
    return names


def path_roots(name, rows):
    return [f"C::Object::Submit::Observed::{name}::{side}::steps" for side in rows]


worker = PoolFunction("uv__queue_work", "submit", submit_inputs.collect, submit_source.propose, asm, controls,
                      path_roots=path_roots)


if __name__ == "__main__":
    worker.main(__doc__)
