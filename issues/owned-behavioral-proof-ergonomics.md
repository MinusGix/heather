---
title: owned fn behavioral property proofs: make proving sort_u64 / uf_union / lex_tokens specs trivial with cs_grind
status: open
labels: [ownership,tactics,proofs,ergonomics]
area: heather-in-heather
milestone: [nh-ownership,lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-12
---

Getting `owned fn` to compile to verified x86-64 proves that the machine code
implements the Heather `owned fn` source (`[[compile-owned-end-to-end-certificate]]`),
but the full value proposition of Heather is that **proving behavioral
properties of those functions** (e.g. `sort_u64` returns a sorted permutation,
`uf_union` maintains union-find equivalence classes, `lex_tokens` partitions
`[0, n)` into valid tokens) should also be short, natural, and largely
discharged by `cs_grind()` / `induct_grind()`.

## What to test and smooth out

Once `sort_u64`, `uf_union`, and `lex_tokens` compile cleanly, prove their
abstract behavioral specifications and record every friction point:

1. **`uf_find` / `uf_union`** (done 2026-12-04, below): root preservation, path-halving preserves
   equivalence relation, `uf_find(parent, n, a) = uf_find(parent, n, b)` after
   `uf_union`.
2. **`sort_u64`:** output is sorted (`∀ i j, i < j < n → xs'[i] <= xs'[j]`)
   and is a permutation of the input (`Permutation(xs, xs')`), using an inner
   and outer loop invariant.
3. **`lex_tokens`:** emitted token spans are non-overlapping, within `[0, n)`,
   and match the token grammar.
4. **End-to-end composition:** show how a 1-line behavioral theorem over the
   surface `owned fn` composes with `compile-owned`'s `<p>_end_to_end` theorem
   so the certified x86 binary itself is proved to sort / union-find / lex.

## Stress test 1: union-find (2026-12-04)

`lib/_tests/lang/ownership/owned_union_find_tests.hthr`: path-halving
`uf_find(parent: &mut List<u64>, n, start)` and `uf_union(parent, n, a, b)`
(smaller root linked under the larger). `compile-owned … uf_union --run`
places 3 routines, 451 bytes, certificate kernel-checked through
`EndToEnd`, and runs (`parent = [3, 1, 2, 3, 4]`). Proved with **no
axioms** (`heather axioms … --deny-axioms`) against an abstract root
function `uf_root(p, n, x)` (climb while the parent is above `x` and below
`n`) and `UfValid(p, n)` (length `n`, entries below `n`, `i <= parent[i]`):

| Property | Theorem | How it closed |
|---|---|---|
| length kept by `uf_find`, `uf_union` (no premise) | `run_len`, `uf_find_len`, `uf_union_len` | `induct uf_find::run(p, x, fuel); all_goals { by cs_grind() }`; `uf_union`'s by three branch lemmas |
| select-after-store at word indices | `par_put_same`, `par_put_other` | `by cs_grind()`, **only** after the new `owned_laws.hthr` pack; before it, 10 000-request budget exhausted |
| which branch `uf_union` takes | `uf_link_lt/gt/eq` | `by cs_grind()` (blocking-scrutinee rewrite) |
| `uf_find = run`, `uf_union = link ∘ find ∘ find` | `uf_find_by_run`, `uf_union_link` | `refl` |
| validity kept by a halving step / a link | `halve_valid`, `link_valid` | by hand: record built field by field, `if e: i = x` split, `rewrite` + `bv_omega` |
| halving keeps every root | `halve_root` | by hand: `induct uf_root(p, n, y)` with named arms, ~40 lines |
| the loop keeps validity and roots and answers the root | `run_spec` | by hand: `induct uf_find::run(…)` with the invariant as theorem premises (reverted into `ih`), ~20 lines |
| `uf_find` answers a root of the forest it leaves | `uf_find_spec`, `uf_find_root` | one line from `run_spec` / two lines |
| after `uf_union`, `a` and `b` share a root, their classes merge, every other class is untouched | `uf_union_spec` (`Merged`), `uf_union_joined` | by hand: `link_root` by `induct uf_root`, a lo/hi case lemma, `∨` bookkeeping, transport across the two finds |

About 280 lines of specification and proof for ~25 lines of program: 8
`cs_grind()` calls carry real steps, 26 `bv_omega` calls carry the word
arithmetic, and the rest is hand-written structure.

### Friction, in order of cost

1. **No loop invariants on `owned fn` loops** ([[owned-loop-invariant-facts]]):
   `while … invariant P` is refused in an `owned fn` (the lifted loop's
   squashed fact parameter is not reflected). So the invariant is premises
   of a theorem over the lifted `uf_find::run`, and the loop's `decreases`
   cannot lean on it: `uf_find` carries a fuel counter and the proof needs
   an extra fuel-adequacy invariant (`n - x <= fuel`, `fuel_step`). There
   is no `ensures` either: postconditions are separate theorems.
2. **`induct_grind()` cannot follow the lifted loop**
   ([[induct-grind-functional-induction]]): it only does structural
   induction on variables, so every loop proof starts with a hand-written
   `induct uf_find::run(…)`. That `induct` itself works well: arms
   `True::True` / `True::False` / `False` with the loop test and the
   `break` test as propositions (`0 < fuel`, `parent[x] = x`) and the
   invariant premises reverted into `ih`.
3. **Word guards vs word propositions** ([[word-guard-proof-gaps]]): a
   specification function's `if x < q && q < n` is a `Bool` guard of
   `unsigned_lt_bit`s, and nothing proves such a guard goal from `x < q`,
   `q < n` (not `omega`/`bv_omega`, `known`, or `reflect`): `root_up` /
   `root_stay` exist only to wrap a guard `match`. `bv_omega` also skips
   the binder of `if e: y = x` on words (needs a `toNat_of_eq` let), does
   not read a record hypothesis's fields (`let l = v.len;`), and treats
   `par(p, x)` and its unfolding (as the lifted loop's arms spell it) as
   different atoms.
4. **`u64`/`Nat` index bridging** at writes: `owned fn` writes are
   `xs.put(i.toNat(), v)` and the sequence frame laws want `k ≠ i` on the
   `Nat`s, which a word `y ≠ x` in context does not give, and there was no
   law for the written index's read. Fixed here by
   `lib/lang/ownership/owned_laws.hthr` (below).
5. **`cs_grind()` fails silently on small goals.** `par(put(p, lo, hi), i) < n`
   with `par(p, i) < n` and `i ≠ lo` in scope, `uf_root_root`'s arms, and a
   two-level `Bool` split (`uf_link_len`) all end in "made more than 10000
   requests without finishing", with none of the per-branch trace a
   saturated failure gives; a registered `Rewrite` rule does not fire
   inside a word `<` goal (it does inside `=` and `∨` goals).
6. **`∨` bookkeeping is manual**: the merge spec ("`a`'s and `b`'s classes
   join, the rest stay") needed two small lemmas (`ends_into`,
   `ends_not_lo`) of `∨`/`∧` shuffling that `cs_grind` did not attempt.
7. **`rewrite` does not see through a user wrapper under `∨`** (`halve(p, x)`
   for `p.put(x.toNat(), …)`): the `put` laws were restated over `halve`
   (`par_halve_at`, `par_halve_other`). It did under `<`.
8. **Lint noise**: `--review` reports a redundant motive at every `decreases`
   (owned `while` and spec function alike, [[review-lint-redundant-motive-on-generated]])
   and an unused payload for binders only `bv_omega` / `grind` read
   (following it breaks the proof; [[unused-payload-lint-statement-if-decreases]]).

What was *not* friction: the lifted loop's names (`uf_find::run`,
`uf_find::State` with fields `parent`, `x`, `fuel`, `uf_find::run_unfold`)
are discoverable from error messages, `uf_find(p, n, s).after/.value`
unfold to the loop's state by `refl`, and an `owned fn` calling another
(`uf_union` → `uf_find`) composes by `refl` into the callee's results, so
the callee's theorem is reused unchanged.

### Design note: why link by index

Arbitrary linking (`parent[ra] := rb`) is correct but `uf_find`'s fuel `n`
then needs "every root path is at most `n` long", an acyclicity +
pigeonhole argument (`Fintype::pigeonhole` / `List::nodup_sub_len` exist
but the path-as-list bookkeeping does not). Linking the smaller root under
the larger makes `i <= parent[i]` an invariant, so climbing is bounded by
`n - x` and `uf_root` terminates by a plain word measure. Union by rank /
size would need a second `&mut List<u64>` and a ghost potential; it is the
natural next stress test once loop invariants are available.

### Rule pack added: `lib/lang/ownership/owned_laws.hthr`

`GrindRule(List::put, Rewrite, [List::len_put, List::nth_put_same,
List::nth_put_other, List::nth_put_word_other])`, the last taking the
word disequality `j ≠ i` itself. With it `par_put_same` / `par_put_other`
went from a 10 000-request failure to `by cs_grind()`. It did not shorten
the bigger proofs much: their cost is items 1–3 above, not the store laws.

### Next magick, by leverage

1. [[owned-loop-invariant-facts]] (then `ensures`): the invariant on the
   loop, the measure free to use it, `Loop::rule`-style obligations.
2. [[induct-grind-functional-induction]]: `by induct_grind()` for a
   property of a lifted loop whose arms are store/length laws.
3. [[word-guard-proof-gaps]]: word guard goals from word facts, so a
   specification can be written with `<` and proved with `bv_omega`.
4. A `cs_grind` failure on request budget should report the branch and
   solver it was spending on, as a saturated failure does.

## Likely "magick" to discover & build here

- Surface `invariant` / `ensures` clauses on `while` / `for` / `owned fn` that
  desugar to clean induction obligations handed to `cs_grind()` / `omega`.
- Standard registered `GrindRule` / `FrameRule` packs for `List::update`,
  `Sorted`, `Permutation`, and `u64`/`Nat` index bridging (`i.toNat()`).

## Related
- [[owned-ergonomics-and-magick]]
- [[compile-owned-end-to-end-certificate]]
- [[owned-nested-loop-mut-buffer]]

## Log

- 2026-12-04: Stress test 1 (union-find) recorded above; items 2–4 still open: `owned_union_find_tests.hthr` proves length, validity and root/merge properties of `uf_find`/`uf_union` with no axioms; `owned_laws.hthr` registers `List::put` laws; filed [[owned-loop-invariant-facts]], [[induct-grind-functional-induction]], [[word-guard-proof-gaps]]. `sort_u64` and `lex_tokens` remain (blocked on [[owned-nested-loop-mut-buffer]] and [[loop-auto-decreases-and-monotonicity]]).
- 2026-12-04: Items 2 and 3 are fixed — induct_grind follows a lifted loop by functional induction ([[induct-grind-functional-induction]], run_len is by induct_grind()) and bv_omega/reflect prove word guards from word propositions and read if-binders and record fields ([[word-guard-proof-gaps]]); the union-find tests lost those workarounds.
- 2026-12-05: Stress test: `memchr8` (examples/owned-native/dropin.hthr, stage D0 of docs/native/verified-drop-in-equivalence-design.md) is proved against a recursive `first_index` spec with no axioms: three `first_index` lemmas by `induct first_index(s, c)` (one by `omega` in every arm), and the loop by `induct memchr8::run(…)` with four arms closed by `omega`/`bv_omega` over those lemmas (~60 lines for an 8-line program). `induct_grind()` did not close the `first_index` lemmas (adt_invert split exhausted / request budget). Friction filed: the proven read `s[i]` blocks `induct` on the lifted loop ([[owned-loop-proven-read-no-induct]]), so the loop reads `s.nth(i.toNat()).unwrap_or(0)`; a list longer than 2^64 needs a `fits` premise because `len_u64` wraps.
- 2026-12-05: The proven read `s[i]` no longer blocks `induct` on a lifted loop ([[owned-loop-proven-read-no-induct]], closed), and `memchr8` now reads `s[i]`. Remaining friction: the arms state the read with the hidden proof the loop found, which a proof cannot spell (`_` is not a term placeholder, and a `?` goal hole is not solved by unification). To relate it to `nth`, the proof states `at_is_nth` and applies it by `grind_using(["at_is_nth"], [])`, which binds the proof by matching.
- 2026-12-11: Stress-test re-check under unified `hgrind` (`[[hgrind-proof-power-conjunctions-and-splits]]`): items §5 and §6 (`uf_link_len`, `ends_into`, `ends_not_lo`, and `par(p.put(lo.toNat(), hi), i) < n` from `i ≠ lo`) now close in 1 line via `by cs_grind()` (`owned_union_find_tests.hthr`). Added `Or`/`And` premise discharge in `hgrind_ematch.hthr` (closing the `Merged` transport subcases `p_mt_merged_inl`/`p_mt_merged_inr`/`p_mt_kept` in ~1s under `hgrind_with([], split_depth := 0)`) and exact-hint short-circuit before record-goal splitting in `solver_push_inv.hthr` (closing nested record fields like `Merged.valid` directly from `m.valid`). Remaining union-find friction: `link_valid`/`halve_valid` need an explicit `u64` equality split (`i = lo ∨ i ≠ lo`), and `merged_transport` under `cs_grind()` expands recursive `uf_root#body` too deeply at `max_gen := 3`.
- 2026-12-12: The memchr8 proof now infers the read bound from the branch via transitivity. [[grind-competing-read-bound]] tracks the reduced grind_using failure with two bound proofs.
