---
title: omega / bv_omega / elab: not_and_elim_false, induct name-collision cert, and large Nat match blowup
status: closed
labels: [omega,tactics,elab,bug]
area: tactics
created: 2026-12-06
updated: 2026-12-06
---

Four concrete tactic and elaborator bugs surfaced while verifying
`lib/std/data/swiss_swar.hthr` and `lib/std/data/swiss_table.hthr` (alongside
[[omega-reduced-literal-spelling]]):

1. **`omega` emits uninferred `omega::not_and_elim_false` when `¬(A ∧ B)` is in scope.**
   Having a negated conjunction hypothesis `h: ¬(A ∧ B)` in local scope causes
   `omega` to emit an application of `omega::not_and_elim_false` whose implicit
   arguments fail to infer, aborting even when `h` is irrelevant to the goal.
2. **`bv_omega` inside `induct` emits a bogus `nth0(k, __omega_atoms)` certificate on name collision.**
   When a local `u64` binding inside an `induct f::run(...)` arm shares a name
   with a field/variable of the loop state (e.g. `found`), `bv_omega` emits a
   certificate indexing `__omega_atoms` at a mismatched binder that the kernel
   rejects.
3. **`omega` fails with `"could not spell a natural expression"` on reduced applications.**
   Even after `50b4e469a`, reduced expressions from `if`/applications lacking a
   source span (e.g. `f(k)` in `fin_inj_surj`, `toNat(match ...)`) still fail
   spelling in `omega` (see also [[omega-reduced-literal-spelling]]).
4. **Large (64-arm) nested `Nat` `match` elaboration blows up (>240s).**
   Elaborating a 64-arm structural `Nat` `match` (for bit positions `0..63`)
   timed out past 240s; replacing it with a 15-line `Bool` reflection checker +
   `refl` elaborated and checked in <5ms.

## Done when

- `omega` succeeds cleanly with an unrelated `¬(A ∧ B)` hypothesis in scope
  (regression in `lib/_tests/std/tactic/omega_tests.hthr`).
- `bv_omega` inside `induct` handles local `u64` bindings shadowing loop state
  variables without emitting a mismatched `nth0` certificate.
- `omega` spells reduced function applications (`f(k)`) in `fin_inj_surj`-shaped
  goals without manual helper lemmas.
- Diagnose and bound the quadratic/exponential cost on multi-arm `Nat` matches
  (e.g. 64-arm `match n { 0 => ..., 1 => ..., ... }` elaborating in <2s).

## Log

- 2026-12-06: 2026-12-06: Resolved. (1) `not_and_elim_false`: did not reproduce on master with an unrelated `¬(A ∧ B)` in scope (plain, a defined conjunction, mixed with arithmetic, shadowed, and one the proof needs). The split now types both branch binders (`(a: ¬(A)) ⊢ …`), so the generated call no longer relies on inferring them from the branch; regressions `omega_unrelated_not_and*`, `omega_used_not_and` in `omega_tests.hthr`. (2) `bv_omega` under `induct` with a local `u64` shadowing a loop state name: the `bv_omega` arm generated and checked its certificate in the written context, where the shadowed name spells the inner binding, so the atom list named the wrong variable (`nth0(k, __omega_atoms)` against a mismatched list). It now uses `omega_cert::source_context` (shadowed binders renamed `__omega_local_N`) as `omega` does; regressions `shadowed_word_*` in `bitvec_omega_tests.hthr`. (3) Reduced literals/applications: [[omega-reduced-literal-spelling]]. (4) The 64-arm match: a plain 64-arm structural `Nat` match was never the cost (0.13s). The blowup is pending match equations (dependent-match-compiler §4.3) under a reader: `omega` wants every pending equation in scope, so each level of a nest retried the levels below it, 2^n runs of the reader (16 deep: 17s; 12 deep: 4095 exhausted runs). A match whose reader also wanted an enclosing match's equation now defers its retry to that match, which binds its own equation and then each deferred one eagerly (`DeclAttempt::match_eq_{deferred,eager,no_defer}`); if that convoy fails, the old procedure runs (a convoy context can be weaker: the plain match refines a hypothesis by the dependent motive, `at: len(Cons(h, t)) = k + 1`, where the convoy leaves `xs = Cons(h, t)`, which `omega` does not read through). Now 16 deep 0.2s, 32 deep 0.5s, 64 deep ~3.7s, of which 2.6s is checking the certificate for 64 chained equations ([[omega-certificate-long-equation-chains]]). Rail: `crates/elab/tests/match_equation_nesting.rs` (exhausted-run count, 4095 on master at depth 12, constant now); shapes in `omega_tests.hthr` (a 64-arm `Nat` function, a 32-deep tower).
