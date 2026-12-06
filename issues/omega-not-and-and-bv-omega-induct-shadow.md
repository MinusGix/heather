---
title: omega / bv_omega / elab: not_and_elim_false, induct name-collision cert, and large Nat match blowup
status: open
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
