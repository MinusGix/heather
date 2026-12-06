---
title: bv_decide: constant-multiplier shift-and-add, opaque unfolding guard, and BitVec mux/alias shapes
status: closed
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

## Log

- 2026-12-06: Landed all four parts (`docs/tactics/bv-decide-design.md`, "Multiplication by a constant" through "Shared words"):

  1. `Circ::mul_words` puts a constant operand on the row side, and `Circ::mul_row` skips a row whose multiplier bit is constant false (`Circ::multiplier_makes` proves both branches). Gates for one 64-bit multiply, excluding inputs: broadcast `0x0101010101010101` goes from 7,224 to 1,981, and Fibonacci `0x9e3779b97f4a7c15` goes from 13,047 to 9,796; a variable × variable multiply is 19,909. The cost model counts only the set constant bits (`bv_mul_bits`). `(b & 0xff) * 0x0101… = splat_or(b)` now decides, and `swar_splat_mul_eq_or` is `by bv_decide()`.
  2. `bv_decide_tiers` tries three readings in order: helper calls as opaque word atoms, then one level opened, then the plain reading. A `Satisfiable` opaque reading falls through to the next tier instead of reporting a counterexample. `(swiss_hash(k) & 0x7f) < 0x80` decides directly; `low7_lt_80` and `low7_mask_ff` are gone.
  3. When the plain reading is over budget, a reading with `share` makes each opened call and each repeated memo hit a def atom: its equation is one hypothesis, and the bridge discharges it by `same`. The finding is in [[bv-decide-shared-subcircuits]].
  4. A statement head that is not a recognized proposition is unfolded, with a whnf fallback (`bv_alias`). `IsCtrlMask`-style aliases decide as goals and as hypotheses. `if` at `BitVec(n)` decides through the existing `SIte` reading and split (tests `pick_word`, `mux_mask`, `mux_halves`, `mux_inline`). The bitwise-mux circuit itself is deferred: it needs Boolean term atoms with read-back lemmas, which is noted under Open in the design doc.

  Remaining limit: a full Fibonacci-multiply blast still passes the gate but exceeds kernel fuel when checked (29,390 clauses; the piece obligation needs 3.4× the budget). That is [[bv-decide-literal-cost]] territory.
