---
title: Compile functions that call other functions
status: open
labels: [compiler, x86, proofs, lost-in-cutover]
area: heather-in-heather
created: 2026-09-07
updated: 2026-12-24
milestone: [nc-way-down]
---

The new compiler refuses every function that calls another one. For example, both of these are read
from their source, and only `mix` becomes machine code:

```
fn mix(a, b: u64) → u64 { (a * b) ^ (a + b) }
fn mix::native → Native(mix) { by read }

fn twice(a, b: u64) → u64 { let c := mix(a, b); mix(c, a) }
fn twice::native → Native(twice) { by read }
```

Five of the 69 routines in `lib/native/examples` are refused for this reason, `twice` among them
(`lib/native/examples/calls.hthr`). The previous compiler had calls, recursion and several exported
functions that share callees.

`docs/native/compiler-design.md` §10 says how it fits in: a call is one more operation, after which
the registers that the callee may change are unknown, and the callee's theorem is the meaning of the
call. What it needs:

- **The stack that a routine needs** is its own frame and the deepest of its callees. A bound by the
  routine's place in the program is sound but far too large.
- **Only the registers in use are saved.** In the old compiler a call first saved all eight. Saving
  only the live ones took a fifth of the instructions out of SHA-256.
- **The stack is aligned** to 16 bytes at calls that C code may receive.
- **Recursion** has a bound on its depth, or becomes a loop where the reader can make one.
- **Where things go.** A call to another routine needs that routine's address, so the program is
  laid out as a whole, and a jump that doesn't fit is refused.

## Done when

`twice` compiles with a theorem like `sum_right` in `lib/native/examples/machine.hthr`, and so does a
function that calls itself.

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-calls-stack-frames.md`.

## From merged issues

- [[native-procedure-contracts]]: - [[native-procedure-contracts]]: What a caller may assume about a routine follows from the routine's own theorem and is not written by hand: which registers it changes, how much stack it uses, which buffers it writes. One test was never made: a routine that writes above its own return address must be refused.
