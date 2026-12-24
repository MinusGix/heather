---
title: "One tactic to try first: ground, with rules that fire by themselves"
status: open
labels: [tooling, elaboration, metaprogramming, design, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-08-05
updated: 2026-12-24
---

There should be one tactic to try first on a goal that follows from what is in scope. Two compete today, and both miss a part of it.

| Goal | `ground` | `grind` |
|---|---|---|
| `f(f(f(a))) = a, f(f(f(f(f(a))))) = a ⊢ f(a) = a` | works | works |
| `Some(x) = Some(c) ⊢ x = c`, and a clash `None = Some(c)` | works | the first fails |
| `P ∨ Q, P → Q ⊢ Q`, `P ∧ Q ⊢ Q ∧ P`, `a ≠ b ⊢ b ≠ a` | works | "constant pattern binding every parameter" |
| `h: ∀ n, f(n) = 0 → g(n) = 0`, `f(k) = 0 ⊢ g(k) = 0` with `h` given | works | same error |
| `h: ∀ n, P(n) → Q(n)`, `P(2) ⊢ Q(2)` with `h` given | fails | same error |
| `tr: ∀ a b c, R(a, b) → R(b, c) → R(a, c)` over two steps | fails | same error |
| `P(3) ⊢ ∃ n: Nat, P(n)` | fails | not tried |
| `a < b ∨ b <= a` | fails | not tried |

`ground` has about 2,000 uses in `lib`, `grind` none. The old library had 13 files with `by grind`, 53 with `cs_grind` (tests, splits and
invariants of programs) and 40 with smaller solvers built from it.

## Wanted

- **One name.** `ground` is the better base ("goals without quantifiers"), and that it learns what is left of `grind`: use a given or registered
  rule at every place where its pattern fits, also when the rule proves `Q(n)` and not an equation, and find the middle term `b` of a chain.
- Rules are registered (`register grind name;` has 11 uses for tests of the form `When`).
- **When it's stuck, it says what it knows**: which values it found equal, which rules never fired and what each lacked,
  which cases stayed open. "need `a = b` to join `f(a, k)` and `f(b, k)`" was a message of the old one. Today's `ground` prints the facts.
- It reports which of the given rules it used, so that long lists can be shortened.
- Costs stay in line with the number of facts. The old one ran out of memory on groups of six conclusions with many equations in scope.

Proved engines in Heather that nothing uses: `lib/std/tactic/cc` (congruence closure, rule matching, conflict search) and
`lib/std/tactic/sat/cdcl*.hthr`. Designs: `docs/tactics/ground-design.md`, `docs/tactics/grind-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/grind-port.md`.

## From merged issues

- [[grind-near-match-new-terms]]: When a rule fits with a value that occurs nowhere yet, such as `ys := g(zs)`, the rule should still fire and bring that value in. And a rule that didn't fit in one round has to be tried again after new facts come in.
- [[grind-reduct-fields]]: Values of a `codata` type: from `obs(CTau(t)) = OTau(u)` it should follow that `u` is `t` as the goal writes it, not as the kernel spells it after computing.
- [[consumer-proof-resources]]: The proofs were about inserting into and removing from a hash table (SwissTable). Six conclusions from one set of equations overflowed the stack or asked for 4.8 GB, and it depended on which equations were in scope.
- [[egraph-scaling-structures]]: For graphs with hundreds of nodes the proved graph library needs a table of signatures, the smaller class joined into the larger, and lookups that don't scan. Its soundness theorem allows this: each join is checked in the graph where it is made, so a faster search needs no new proof.
- [[dependent-field-injectivity]]: A field whose type depends on an earlier one: from `Mk(a, p) = Mk(b, q)` with `Mk(n: Nat, p: n = n)` follows `a = b`, and then `p` and `q` are equal along that equation. The old checker gave only the first. `by ground` gives neither today.

## From the audit of 2026-12-24

- The audit counts `cs_grind` 429 times in 53 files, the 18 `solver_…` tactics 447 times in 40, `cdcl_cc` 92 times and `by grind` 129 times. `by ground` is used about 2,000 times today; `by grind` not once.
- Proved parts that nothing uses: `lib/std/tactic/cc/{hgrind_core,dag_grind,egraph_conflict,forest_cc,incremental_grind}.hthr` and `lib/std/tactic/sat/{cdcl,lrat}.hthr`.
