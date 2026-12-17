---
title: Split nat, int and ordered_field so their theories can be proved by the tactics built on them
status: open
labels: [stdlib,modules,tactics,cleanup]
area: mathematics
created: 2026-11-08
updated: 2026-12-17
---

The arithmetic tactics import the theories they automate, so those theories
are proved without them:

| module | lines | tactic that imports it |
|---|---|---|
| lib/std/num/nat.hthr | ~2,500 | `omega` (imports bool, int, list, logic, nat) |
| lib/std/num/int.hthr | ~2,000 | `omega` |
| lib/std/algebra/ordered_field.hthr | ~1,200 | `linarith` (imports ordered_field, ring, omega) |
| lib/std/algebra/semiring.hthr | ~440 | `ring` |

In nat.hthr, `Nat::lt_of_le_of_ne` (14 lines), `Nat::le_add` (`n <= m → n +
(m - n) = m`, 15 lines) and `Nat::lt_trichotomy` (20 lines) are recursions
over linear facts that `omega` states in one line anywhere downstream
(some of them may be lemmas `omega`'s certificate cites, which is what the
split below has to find out). `Nat::max_le` is three nested case analyses
"because the goal mentions all three values and the hypotheses have to be
convoyed past two of them"; `omega` cannot help there yet either, since it
reads `max` as an atom ([[omega-reads-min-max]]).
`ordered_field.hthr` is where the hand `le_respects(…, same_refl(), …)`
chains concentrate (127 setoid-plumbing lines). And when a fact is wanted
*with* automation it moves out of its home: real_fn.hthr opens with
"The bound lemmas at the top (`OrderedField::half`, `below_both`, `shrink`,
…) are facts about an ordered field and would live in `ordered_field.hthr`,
but their proofs are `linarith` and `nlinarith` calls and the `linarith` kit
imports `ordered_field`; they live here … until that edge is cut." That
contradicts the project rule that a type's facts live in its own file.

## Direction

Split each module into the part its tactic's certificate needs and the
rest, and keep one name for clients through `export` (lib/std/parser/parser.hthr
re-exports `parser_core` and `parser_combinators` this way):

- `nat_core` / `int_core`: the definitions and exactly the lemmas `omega`'s
  soundness cites; `nat` / `int` import `omega` and export the core.
- `ordered_field_core`: classes, instances' laws and the lemmas
  `linarith`/`ring` certificates cite; `ordered_field` imports `linarith` and
  holds the theory, including real_fn's misplaced bound lemmas.

Then reprove by tactic only where it shortens a proof; this issue is the
layering, not a rewrite. Watch the `// lib-closure:` lists
(`scripts/lib-closures --fix`) and the image cut-off: a client importing
`nat` now also replays `omega`'s closure, which may cost more than it saves
for small clients; measure with `scripts/perf ab --source-patch` before
landing.

## Acceptance

- `import nat;` and `import ordered_field;` mean what they mean today to
  every client (no client edits beyond lib-closure regeneration).
- real_fn.hthr's bound lemmas live in ordered_field's theory half.
- A probe in `lib/_tests` uses `omega` inside the `Nat` theory module.

## Related

[[feature-implicit-module-dependencies]], [[std-prelude-facade]];
docs/surveys/stdlib-math-awkwardness-survey.md §4.

## Log

- 2026-11-10: 2026-11-10: the common prelude now imports ordered_field (issues/linarith-rat-without-ordered-field-import.md), so nat, int, omega, semiring, order and ordered_field are inside the prelude's closure. A split here keeps whatever the prelude's import reaches free of the prelude itself; a theory module that moves after its tactic leaves that closure and sees the prelude again.
- 2026-12-13: Wave B2 & B3 landed (`a280af53d`): `scripts/lib-closures`, `crates/cli/tests/lib_closures.rs`, and `crates/elab/tests/support/mod.rs` (`semantic_test_base` / `support::library`) now handle cyclic SCCs natively, and all 21 misplaced `OrderedField::*` / `LocatedAddGroup::abs_le_*` bound lemmas (`half_add`, `half_pos`, `half_lt`, `below_both`, `shrink`, etc.) moved out of `real_fn.hthr` (19), `closed_interval.hthr` (1), and `real_fn_limit.hthr` (1) into `lib/std/algebra/field_division.hthr` (`export import field_division;` in `real_fn.hthr`), alongside cyclic cleanups `frame.hthr` ↔ `nucleus.hthr` and `real_fn.hthr` ↔ `sequence.hthr`. Only the optional `common`-closure tactic cycles (`ordered_field ↔ linarith`, `nat ↔ omega`) remain if desired.
- 2026-12-14: Wave F5 landed:
  - **`{ordered_field ↔ linarith}` 2-module tactic cycle:** Added `import ring; import linarith;` to `lib/std/algebra/ordered_field.hthr`, forming a minimal 2-module SCC `{ordered_field, linarith}` at the top of `common`'s closure (zero impact on `nat`, `int`, `list`, `omega`, `semiring`, `ring`, `bitvec`, `x86_64`). Moved all 19 division-free `OrderedField::*` / `LocatedAddGroup::abs_le_*` scaling & bound lemmas (`two_pos`, `below_both`, `shrink`, `of_nat_nonneg`, `of_nat_zero_mul`, `abs_le_intro`, `abs_le_nonneg`, `abs_le_zero`, `abs_le_neg`, `abs_le_weaken`, `abs_le_sum2`, `abs_le_sum3`, `abs_le_self`, `abs_le_by_cases`, `abs_le_mul`, `abs_le_sq_succ`, `archimedean_mul`, `le_of_forall_pos`, `abs_le_of_forall_pos`) from `lib/std/algebra/field_division.hthr` into `lib/std/algebra/ordered_field.hthr` (`field_division.hthr` retains `OrderedField::inv`/`div`, `⁻¹`/`/` designations, `ordered_sign`+`nlinarith` evidence rules, division laws, and the 3 `/` halving lemmas `half_add`/`half_pos`/`half_lt` whose statements spell `/`, keeping `crates/elab/src/ring.rs`'s `field_division::OrderedField::{inv,div}` lookup and keeping `ordered_sign`/`field_division` out of `common`'s closure). Also simplified 9 verbose hand `le_respects`/`lt_respects`/`calc` proofs in `ordered_field.hthr` (`OrderedRing::{mul_le_mono_l_nonpos, mul_cancel_apart_l, mul_cancel_apart_r}` and `OrderedField::{of_nat_lt_succ, of_nat_pos, recip_pos, recip_neg, recip_lt_recip, archimedean_recip}`) using `ring`/`linarith` with zero declaration-level cycles against `linarith.hthr`. Added probe `lib/_tests/std/algebra/ordered_field_tactic_cycle_tests.hthr`.
  - **Cyclic-upstream demand-first `DeclRecord` replay (`crates/cli/src/{semantic,main,daemon}.rs`):** Because `common.hthr` imports `ordered_field`, putting `{ordered_field, linarith}` in a cyclic SCC puts every non-`common`-closure module onto `load_cyclic_graph`. Extended Wave B1 demand-first replay with `probe_cyclic_clean_closure`, `plan_cyclic_demand_replay`, `run_cyclic_demand_replay`, and `save_cyclic_scc_clean_stamp` across both `--no-daemon` and `--daemon` (including resident `hot_demand` hits), so `import std;` / `import data;` / `import nat;` clients over cyclic `common` (and cyclic facades `analysis`/`locale`) retain demand-first replay (`common warm`: 63.3 ms, `nat` client cold over warm `common`: 120.6 ms, warm: 40.9 ms).
  - **`nat ↔ omega` measured & left acyclic:** Tested adding `import omega;` to `lib/std/num/nat.hthr` (`--limits dev --cache --no-daemon`, release binary). Baseline `nat`: 3-module closure (`logic bool nat`), cold 256.4 ms, warm 29.0 ms (`omega` cold 981.8 ms, `nat` client over warm `common`: cold 76.4 ms, warm 28.8 ms). With `import omega;`: `nat`'s closure expands from 3 to 13 modules with an 8-module cyclic SCC `{algebra, algebra_rel, int, list, nat, omega, relation, relation_props}`, hits a parent-instance demand-ordering error in `lib/std/num/int.hthr:1569` (`instance Group<Int>(Int::add)` missing inherited fields `assoc, unit, unit_l, unit_r`), and spends 821.1 ms cold (3.2× baseline) just to fail partway through `int.hthr`. Left `nat.hthr` acyclic.
- 2026-12-17: The `{ordered_field, linarith}` cycle is refused by every caller of the strict `loader::load_graph` (the core-kernel sweeps, `probe`, `web-bundle`, `export k0`, the frontend bench corpus): `import cycle: ordered_field -> linarith -> ordered_field`, eight test targets red at master 1b52f37. Recorded in [[master-pr-lane-red-1b52f37]] §1; either those callers learn the SCC as `lib-closures` and `support::library` did, or the cycle is undone.
