"""Controls for automatic frame checks. None of these instruction sequences is executed."""

from dataclasses import replace
import subprocess

from audit import symbols
from field_checks import refuses
import footprint as fp
from k1 import check, require


def controls(out):
    out.mkdir()
    # A and B differ in result only. A good frame proof must accept
    # both. The rest violate precisely the stated frame contract.
    programs = {
        "a": "mov $1, %eax",
        "b": "mov $2, %eax",
        "field": "mov 8(%rdi), %rax",
        "saved": "mov %rdi, %rbx",
        "write": "mov %rsi, 8(%rdi)",
        "direction": "std",
    }
    source = out / "frame.s"
    source.write_text(".text\n" + "".join(
        f".globl {k}\n.type {k},@function\n{k}:\n  {s}\n  ret\n.size {k},.-{k}\n"
        for k, s in programs.items()))
    obj = out / "frame.o"
    subprocess.run(["as", "--64", source, "-o", obj], check=True)
    data = obj.read_bytes()
    table = symbols(obj)
    dis = fp.hints(obj)

    def entry(name):
        start, size = table[name]["offset"], table[name]["size"]
        plan = fp.candidate(dis, "sysv", start, size)
        return name, start, plan

    good = out / "different.hthr"
    good.write_text(fp.IMPORTS + "\n" + fp.part("Good", data, [entry(k) for k in ("a", "b", "field", "write")]))
    check(good, wire=good.with_suffix(".k1"), seconds=1500, arena_fuel=3_000_000_000)
    print("Checked two different returns, an eight-byte read and an eight-byte write.", flush=True)

    def negative(label, row, marker):
        text = fp.IMPORTS + "\n" + fp.part("Bad", data, [row])
        refuses(out / (label + ".hthr"), text, "returns", marker=marker)
        print("Refused", label, "at returns", flush=True)

    negative("callee_saved", entry("saved"), "Refl()")
    name, pc, plan = entry("field")
    require((plan.size, plan.delta) == (8, 8), plan)
    negative("too_short", (name, pc, replace(plan, size=4)), "Rights::reading")
    negative("wrong_field", (name, pc, replace(plan, delta=16)), "Rights::reading")
    # Ask for read-only access or the wrong stored value with the actual store.
    name, pc, setter = entry("write")
    require((setter.size, setter.delta, setter.write) == (8, 8, "rsi"), setter)
    negative("unpermitted_store", (name, pc, replace(setter, write=None)), "Rights::reading")
    negative("wrong_value", (name, pc, replace(setter, write="rdx")), "input.landing")
    negative("direction_flag", entry("direction"), "g.up")
