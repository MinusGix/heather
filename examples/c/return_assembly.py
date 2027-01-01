"""Propose a restore proof from a decoded tail and the matching prologue."""

import re

from k1 import require
import owner_linked


def pops(row, pushes, body):
    """Supply explicit checked stack loads and uses of live nonvolatile registers."""
    abi = row["abi"]
    remaining = owner_linked.preserved(row, pushes)
    reg = {}
    proof, steps = [], []
    at = "z.gpr.rsp"
    for z in body:
        line = z["hint"]
        if re.fullmatch(r"xor\s+%eax,%eax", line):
            continue
        adjust = re.fullmatch(r"add\s+\$(0x[0-9a-f]+),%rsp", line)
        if adjust:
            # An ADD can also discard a padding push (e.g. push %rax).
            at += f" + bv({int(adjust[1], 0)}, 64)"
            continue
        pop = re.fullmatch(r"pop\s+%(r[a-z0-9]+)", line)
        require(pop and pop[1] not in reg, "unrecognized restore")
        r = pop[1]
        proof.append(f"have pop_{r}: Work::Pop(own, z.mem, {at}, v.gpr.{r}) := {{ rw(sp); by c_pop(h) }};")
        reg[r] = f"pop_{r}.word"
        steps.append(f"pop_{r}.read")
        at += " + bv(8, 64)"
    require(sorted([*reg, *remaining]) == sorted(owner_linked.nonvolatile(abi)),
            "register not accounted for")
    for i, r in enumerate(remaining):
        proof.append(f"have held_{r}: z.gpr.{r} = v.gpr.{r} := Work::Resident::item(stay, {i}, Refl(), Refl());")
        reg[r] = "held_" + r
    proof.append(f"have target: Work::Pop(own, z.mem, {at}, v.returnTo()) := {{ rw(sp); by c_return(h) }};")
    proof.append(f"have top: {at} = v.gpr.rsp := {{ rw(sp); by c_address }};")
    saved = "Work::Restored::saved(" + ", ".join(reg[r] for r in owner_linked.nonvolatile("sysv")) + ")"
    extra = "Refl()" if abi == "sysv" else (
        f"Work::Restored::windows({reg['rdi']}, {reg['rsi']}, Work::Resident::vectors(stay))")
    done = f"""Work::Final::mk(
                    HasReturned::mk(target.word, Work::Restored::plus(top), {saved}, Work::Resident::controls(stay), up),
                    {extra}, Refl())"""
    steps.extend(["target.read", "target.lands(h.call.lands)"])
    return "\n            ".join(proof), steps, done
