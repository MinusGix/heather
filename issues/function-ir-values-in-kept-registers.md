---
title: Keep values in registers over calls and loops
status: open
labels: [native, x86, ir, planner, proofs, lost-in-cutover]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-11-12
updated: 2026-12-24
---

A value that is needed after a call, or in every round of a loop, should stay in a register:

```
fn mix(a, b: u64) → u64 { (a * b) ⊕ (a + b) }
fn chain(k, x: u64) → u64 { let a := mix(x, k); let b := mix(a, k); mix(b, k) }
```

`k` lives over two calls. A call may change nine of the registers, and six it must give back as they were (C's convention). `k` belongs into one of
those six. Calls aren't compiled at all today ([[x86-calls-stack-frames]]), and the plan of `lib/native/machine/plan.hthr` has not
met this question yet. The old compiler put such values on the stack at first and learned to keep them later.

What that brought for one block of SHA-256, counted: loads and stores of the frame from 6,306 to 2,230, instructions from 79,955 to 76,685.

## What should happen

- A value that lives over a call goes to a register that calls keep.
- **Only where it pays.** Such a register has to be saved once at the start. Using one for a value on a path that is rarely taken cost more
  than it saved. A value that is used in a loop comes first.
- A parameter that is read after a call is moved once, at the start.
- Arguments are computed in the register where the callee wants them. A value that is already in the right one isn't moved.
- Each loop has its own set of values that it needs. In the old compiler, two loops that tested the same word shared one set,
  which kept values alive for nothing.
- A small function called from many places is told which registers its callee really changes, instead of assuming all nine. Our own functions
  can have a convention of their own. Minus has left that open for design.

The plan is only a suggestion that is tested, so none of this needs a proof.

## Done when

`chain` has no load from its frame, a loop with 13 values has none either, and the instructions per block of
SHA-256 are measured before and after.

## Worth reusing

`git show legacy-final-2026-12:docs/native/native-register-allocation-design.md`. The same file is still in `docs/native`.

The text before the move to K1: `git show legacy-final-2026-12:issues/function-ir-values-in-kept-registers.md`.

## From merged issues

- [[native-register-moves-and-convention]]: In the old compiler a move between two kept places went through a third register, and every procedure saved every register that it might use. With a convention of our own, a procedure says which registers hold its arguments and results, and which it leaves alone.
- [[native-statement-clobbers]]: Registers that only a rare step uses (`rcx` for a shift, `rdx` for a division) can hold a value over all the steps that don't use them.
- [[native-compiled-code-shape]]: The old `cat` copied what it read one byte at a time, with every counter in memory. Both halves are goals now: registers here, copying in [[bytes-level-copy-and-halfwords]].
