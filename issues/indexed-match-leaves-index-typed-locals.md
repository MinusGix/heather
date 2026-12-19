---
title: Matching an indexed value leaves locals typed by the index at the outer index
status: open
labels: [frontend,elaboration,matching]
area: language
created: 2026-12-19
updated: 2026-12-19
---

Matching a value of an indexed family refines the goal by the arm's index,
but not other locals whose types mention the index. Lean's equation compiler
generalizes them; Heather leaves them at the outer index, so the arm does not
check:

```heather
fn writeReg({sz: Size}, reg: Reg(sz), v: Bits(sz.bits())) → Sem(True) {
    match reg {
        Low(sz, g) => writeGpr(sz, g, v),   // v: Bits(sz_outer.bits())
        High(r) => …,                       // here sz is 8
    }
}
```

The hand-written convoy checks, and is what the importer prints
(`scripts/lean-import`, `equations()`): the locals whose types mention a
matched implicit become arguments of the match's value.

```heather
    let go: Bits(sz.bits()) → Sem(True) = match reg {
        Low(sz, g) => λ v => writeGpr(sz, g, v),
        High(r) => λ v => …,
    };
    go(v)
```

Met in the x86-64 model's `Insn/ReadWrite` ([[rattle-x86-model-adoption]]);
the shape recurs wherever an operand's width is an index.

A related refusal comes late. When the arm's field has the index's name, the
elaborator accepts the arm and the kernel rejects it, with a message that
says only that the types "differ in something the display does not show":

```heather
inductive R: (s: Nat) → Type { L(s: Nat, k: Nat): R(s), H(k: Nat): R(8) }
fn f({s: Nat}, r: R(s), v: BitVec(s)) → BitVec(s) {
    match r { L(s, _) => v, H(_) => BitVec::ofNat(0) }
}
// error[conv/mismatch]: the kernel rejected `f`: this has type `BitVec(s)`
//   where a type that displays the same is expected
```

Fix: generalize the locals typed by a matched index in each arm (the convoy
done by the elaborator), or at least refuse in the elaborator, naming the
local whose type keeps the outer index.
