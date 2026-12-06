---
title: bv_decide: constant-multiplier shift-and-add, opaque unfolding guard, and BitVec mux/alias shapes
status: open
labels: [bitvec,solver,tactics,perf]
area: tactics
created: 2026-12-06
updated: 2026-12-06
---

Verifying the 64-bit SWAR SwissTable (`lib/std/data/swiss_swar.hthr`) surfaced
four concrete `bv_decide` scaling and completeness gaps (complementing
[[bv-decide-shared-subcircuits]] and [[bv-decide-goal-shapes]]):

1. **Constant multiplication blasted as full 64×64 variable multiplier.**
   Expressions like `b * 0x0101010101010101` (SWAR byte broadcast) or
   `key * 0x9e3779b97f4a7c15` (Fibonacci hash) blast to **33,986 bits** (past
   the 8,192-bit budget) instead of using shift-and-add over the set bits of
   the constant (for `0x0101010101010101`, just 7 shifted copies — or 3
   shift-and-add doublings — of an 8-bit value!).
2. **Eager unfolding of irrelevant definitions containing `* const`.**
   Proving `(swiss_hash(k) & 0x7f) < 0x80` unfolded `swiss_hash(k)` (which
   multiplies by `0x9e3779b97f4a7c15`) and blew the 8,192-bit budget (33k–66k
   bits), even though `(h & 0x7f) < 0x80` holds for *any* `h: u64` without
   inspecting `swiss_hash`. We had to manually abstract `low7_lt_80(h)` and
   instantiate it with `swiss_hash(k)`. `bv_decide` should first try treating
   unknown function applications as fresh opaque `BitVec` atoms, and only
   unfold definitions selectively when the abstracted problem is falsifiable.
3. **No `let`-sharing across unfolded helper functions.**
   Unfolding chained SWAR helpers duplicates `let`-bound subterms exponentially
   (see also [[bv-decide-shared-subcircuits]]).
4. **Missing `if`-on-`BitVec` bit-mux and predicate-alias unfolding.**
   `bv_decide` does not blast `if cond { a } else { b }` returning `BitVec(n)`
   as a bitwise mux `(mask & a) | (~mask & b)`, and does not unfold simple
   predicate aliases like `IsCtrlMask(m)` into their underlying `BitVec`
   equations (see also [[bv-decide-goal-shapes]]).

## Done when

- `bv_decide` closes 64-bit SWAR broadcast identities involving
  `b * 0x0101010101010101` within the default budget.
- `(swiss_hash(k) & 0x7f) < 0x80` closes directly by `bv_decide` without
  manual abstraction of `swiss_hash`.
- `if c { a } else { b }` at `BitVec(n)` and simple `BitVec` predicate aliases
  are handled directly by `bv_decide`.
