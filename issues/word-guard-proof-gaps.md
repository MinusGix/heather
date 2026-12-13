---
title: Word guards in owned-fn proofs: guard goals from word propositions, if-binders, record fields and unfolded spellings for bv_omega
status: closed
labels: [tactics,bitvec,omega,proofs,ergonomics]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-12
---

Met by the union-find behavioral-proof stress test ([[owned-behavioral-proof-ergonomics]], lib/_tests/lang/ownership/owned_union_find_tests.hthr, 2026-12-04). An `owned fn`'s tests are word comparisons, so its functions and the specification functions written beside them carry `Bool` guards such as `x.unsigned_lt_bit(q) && q.unsigned_lt_bit(n)`, and the proofs mix those with the `u64` propositions `x < q`. Each gap below cost a workaround in that file.

1. **A word guard as a goal, from the propositions.** `uf_root::True(p, n, y, ?)` asks for `y.unsigned_lt_bit(par(p, y)) && par(p, y).unsigned_lt_bit(n) = True` with `lt: y < par(p, y)` and `bn: par(p, y) < n` in scope. `omega`/`bv_omega` refuse ("Omega currently expects `False` or an affine `Int`/`Nat` relation goal"), `known` finds no hypothesis (it reads guards in scope, not word propositions), and `by reflect(And(lt, bn))` has no registered reflection for `BitVec::unsigned_lt_bit` (and fails with an unbound `iff_iff_congr` name inside its `simp`). Workaround, `root_up`/`root_stay`: `match hb: guard { True => uf_root::True(…, hb), False => false_elim(bv_omega) }`. Wanted: `bv_omega` (or `known`) proves a goal `g = True` / `g = False` for a guard of word comparisons by refuting its negation, and `BitVec::reflects_lt` / `reflects_le` / `eq_bit` registered as `Reflection`s.
2. **The binder of `if e: y = x` on words is not a fact for `bv_omega`.** Its generated proof has a `__bv_compare` for every other word equation in scope but none for `e`, so `y = x ∧ y < par(p, y) ⊢ par(p, y) ≠ x` is refused. Workaround: `let et = bitvec_omega::toNat_of_eq(64, y, x, e);` before the call.
3. **A record hypothesis's fields are not read.** With `v: UfValid(p, n)` (`len: p.len() = n.toNat()`) in scope, `bv_omega` does not prove `x.toNat() < p.len()` from `xn: x < n` until `let l = v.len;` is written.
4. **One word, two spellings, two atoms.** The lifted loop's arm hypotheses spell a read `unwrap_or(nth(p, toNat(x)), ofNat(0))` while the specification says `par(p, x)` (its definition), and `omega` treats them as unrelated atoms. Workaround: state the arithmetic as a lemma over plain word variables (`fuel_step`) and instantiate it.
5. **`import tactics` shadows `known`**: a grind helper named `known` (`Graph → List<Inst> → Nat → … → Bool`) is in scope, so `known` in proof position is that function and fails with a type mismatch.

## Done when
`root_up`, `root_stay`, `halve_root` and `run_spec` in owned_union_find_tests.hthr lose their workarounds (no guard `match`, no `toNat_of_eq` lets, no `let l = v.len;`, no `fuel_step`), and `known` works under `import tactics`.

## Log

- 2026-12-04: Fixed all five. (1) bv_omega's guard_goal proves `g = True/False` for &&/||/! over unsigned_lt_bit/unsigned_le_bit/eq_bit tests through new bitvec_omega::guard_* laws (a `&&`-False / `||`-True proves the right part under the left part's assumed verdict, which the nested call reads as a fact); lib/std/tactic/reflect_bitvec.hthr states BitVec::{unsigned_lt_bit,unsigned_le_bit,eq_bit}_{true,false}_iff and registers them as Reflections (exported from tactics). The unbound `iff_iff_congr`: simp's statement rewriter wrote logic's congruences by bare name, resolved in the caller's scope; now qualified (`logic::iff_iff_congr`, …). (2) word_fact decodes an `if e:` binder's El-typed proposition (decide_true(P, bit)) to its equation. (3) local_facts reads non-function record fields as `v.field` (nested records a few levels). (4) Already held: omega's convertible_atom merges `par(p, x)` with its unfolded spelling; the run_spec failure came from facts gaps 2/3 hid. Pinned in tests. (5) grind's helper renamed `inst_seen`. owned_union_find_tests.hthr: root_up/root_stay are `uf_root::True/False(…, bv_omega)`, no toNat_of_eq lets, no `let l = v.len;`, no fuel_step (run_spec keeps one `match up` for the ∨, which bv_omega does not split); zero axioms (--deny-axioms). Tests: lib/_tests/std/tactic/word_guard_tests.hthr, reflect_bitvec_tests.hthr (no `import logic`).
- 2026-12-12: A related loop proof in the README examples now exhausts arithmetic search fuel on the T10 baseline. See [[newlines-induction-search-fuel]] for the reproducer.
- 2026-12-12: Resolved [[newlines-induction-search-fuel]] by retaining exact full bounds during the divisibility check. The original README induction now checks at the default fuel.
