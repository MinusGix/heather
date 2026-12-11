---
title: Verified whole-function computational replacement (`csimp theorem`) for bytecode VM and native lowering
status: open
labels: [optimizer,eval,tactics,native,perf]
area: heather-in-heather
milestone: [hih-passes]
created: 2026-12-10
updated: 2026-12-10
---

Standard mathematical definitions in Heather (`List::rev` as `t.rev() ++ [h]`,
linear `Nat::pow`, non-tail-recursive `List::map`/`filter`, etc.) have clean
definitional unfolding for kernel proofs (`refl` / structural induction), but
can be asymptotically slow when executed in the bytecode tactic VM (`#eval`,
metaprograms, `hgrind`/`cutsat` serialization). For example, `List::rev`'s
$O(N^2)$ append caused 200–650 ms pauses inside `hgrind` and `cutsat` until
we added `List::rev_fast` (`List::rev_acc`) beside it with
`theorem List::rev_fast_eq_rev: xs.rev_fast() = xs.rev()`.

## Design: `csimp theorem` vs `rule theorem`

Heather already has **`rule theorem`** (`registered(RuleEntry)`), which lifts
proved word/ALU expression-pattern rewrites into `FunctionIR` and
`bytes_level_replay`. Bringing arbitrary pattern rewrites into the bytecode VM
risks compile-time overhead and confluence/termination hazards (e.g., `add_comm`
+ `add_assoc`).

**`csimp theorem`** is the clean, orthogonal complement for whole-function
algorithmic replacement (the same separation Lean 4 uses with `@[csimp]`):

1. **Shape:** A kernel-checked theorem of the form
   `f<Ā>(x̄) = f_fast<Ā>(x̄)` (or `f = f_fast`) where the LHS is a single
   defined constant applied to distinct variables:
   ```heather
   csimp theorem List::rev_fast_eq_rev<A>(xs: List<A>): xs.rev() = xs.rev_fast() { ... }
   ```
2. **Where it applies:**
   - **Kernel & proofs:** Untouched — proofs continue to see `List::rev`'s clean
     mathematical definition.
   - **Bytecode VM (`crates/elab` evaluator / tactic runner / `#eval`):** At
     bytecode compilation time, look up each called `GlobalRef` in an $O(1)$
     acyclic `csimp` table and emit a call to `f_fast` instead of `f`.
   - **Native lowering front-end (`owned` / `runtime`):** Optionally rewrite
     head calls via the same verified `csimp` table before lowering.
3. **Safety / acyclicity:** Reject cycles in the `csimp` graph at registration
   time so replacement always terminates in $O(1)$ hops with zero confluence
   issues.

## Related

- `lib/std/data/list.hthr` (`List::rev`, `List::rev_acc`, `List::rev_fast`, `List::rev_fast_eq_rev`)
- `docs/native/optimizer-design.md` (`rule theorem` vs `csimp theorem`)
- `lib/native/function_ir/function_ir_identities.hthr`

## Done when

- A `csimp` registration mechanism validates the equality theorem shape and
  acyclicity, and the bytecode compiler substitutes `List::rev` → `List::rev_fast`
  automatically (verified by an $O(N)$ timing/step test on `List::rev` over a
  2,000-element list in a tactic/`#eval` while keeping `List::rev`'s kernel
  proofs untouched).
