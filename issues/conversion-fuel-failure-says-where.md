---
title: When a limit is reached, say where the steps went
status: open
labels: [diagnostics,kernel,elaboration,performance]
area: heather-in-heather
created: 2026-11-12
updated: 2026-12-24
---

When the kernel or the elaborator runs out of steps, the message says which limit it was and points at the proof. It doesn't say where the steps went:

```heather
fn no(a, b: Nat) → Bool { match nat_le_dec(a, b) { Inl(_) => true, Inr(_) => false } }
theorem a(): no(1000001, 1000000) = false { Refl() }
// the kernel ran out of steps before it could decide this declaration. It may still be correct.
// Prove it in smaller steps, or avoid `Refl()` on a large computation
```

In a large proof this is not enough to act on. `scripts/perf why NAME` says what a declaration that *passes* spends its time on.

## What helped before

Three rounds of work on the old compiler found their cause only with a patch that counted. These three counts were enough:

- **How far off is it?** Run the failed comparison again with twice the steps, a few times. That tells "twice the budget" from "never".
- **What was unfolded?** The number of unfoldings for each definition, the largest forty. When a function's own body is among them, something is being computed that should have been compared by name.
- **Which comparison of two calls was expensive and failed?** The kernel compares the arguments of two calls of the same function before it unfolds them. One line for each such attempt above a threshold, with the function, the cost and the outcome. This was the line that found the cause each time.

Names and counts only, no terms: one of those terms was gigabytes as text.

## A related case

A term that the elaborator or a tactic *built* can be refused by the kernel. The message then says "K1 rejected declaration" with no reason and no place inside the term. When a refusal happens, compare once more and record the first two parts that differ. That needn't touch the path that decides. The old kernel did it so: `locate_refusal` ran the check again and returned the innermost part that failed, with the type it had and the type it needed (`git show legacy-final-2026-12:crates/kernel/src/typing.rs`). `Error` in `crates/k1/src/lib.rs` has ten cases and no place.

## Done when

A flag prints the three counts for the example above and names `nat_le_dec`, and a refused term says which two parts differ. It costs nothing when it is off.

The text before the move to K1: `git show legacy-final-2026-12:issues/conversion-fuel-failure-says-where.md`.
