---
title: Let the run machine, unfold and motive synthesis see a sealed theorem proof
status: closed
labels: [kernel,elaboration,tactics]
area: language
created: 2026-12-01
updated: 2026-12-02
---

A theorem whose statement carries data keeps a sealed proof that the
kernel opens under a stuck elimination
(docs/kernel/theorem-witness-unfolding-design.md, left by
[[theorem-witness-unfolding]]). Three consumers outside the kernel's checks
do not see that proof, so a client that computes with a theorem's witness
gets less there than in a `refl`:

- **The untrusted evaluator** (`crates/run`, `Machine::body`) reads only
  `GlobalBinding::Tm { body: Some(_) }`; a sealed theorem is
  `Stuck("a declaration without a body")` and the whole read falls back to
  the kernel's evaluator. That machine runs `heather eval`, every tactic
  (`host.rs::speak`) and `compile-x86`'s reads. It is correct (the fallback
  answers) but slower, and `HEATHER_READ_TRACE=1` shows it ("left to the
  kernel's evaluator"). Reading `GlobalCtx::sealed` where an erased
  elimination is stuck on a global would close it; the machine erases
  proofs, so it would have to keep the eliminated ones.
- **`unfold`/`body` tactic primitives** (`host.rs::unfold_request`) refuse
  a global without a body ("a theorem's proof is not kept"), which is now
  only true of theorems without data. A tactic reading a `creal` witness
  through its definition is refused.
- **Goal-motive synthesis** (`crates/elab/src/matching.rs`, `motive_of`
  and its rungs) reads the goal reduced and abstracts the stuck positions
  that convert to the scrutinee. A `match T(a)` on a sealed theorem `T`
  under a goal that mentions a definition casing on `T(a)` does not find
  the call, and the arms are checked against the unrefined goal. Probe:

  ```heather
  fn IsZ(n: Nat) → Type { match n { Zero => True, Succ(_) => False } }
  theorem zdec(n: Nat): IsZ(n) ∨ ¬IsZ(n) { match n { Zero => Inl(trivial), Succ(_) => Inr(λ h => h) } }
  fn bitz(n: Nat) → Nat { match zdec(n) { Inl(_) => 1, Inr(_) => 0 } }
  fn IsOne(n: Nat) → Type { match n { Zero => False, Succ(k) => match k { Zero => True, Succ(_) => False } } }
  // `trivial` proves `True`, but `IsOne(bitz(n))` is expected here;
  // passes with `zdec` a `fn`.
  theorem t(n: Nat): IsZ(n) → IsOne(bitz(n)) {
      match zdec(n) { Inl(_) => λ _ => trivial, Inr(no) => λ yes => absurd_of(yes, no) }
  }
  ```

  Making `Nat::le_dec` a theorem broke `Nat::ldiv_bit_parts` the same way.
  Likely the reduced goal's stuck position is read back as the opened
  proof's own `match n` rather than as `zdec(n)`; check how the reader
  spells a sealed glue against a definition's.

None of these blocks anything today: `creal`'s witnesses are read by
`refl` and by kernel conversion, and the deciders stay `fn`s for reasons
that would remain after this (design §7). Each fix should record what it
opens the way the kernel does (`heather_kernel::unseal`), or an opened
proof's edit would not re-elaborate the item that depended on it; the
untrusted evaluator needs that least, since nothing it answers is trusted
without a check.

## Log

- 2026-12-02: Closed (docs/kernel/theorem-witness-unfolding-design.md §6). (1) The untrusted evaluator runs a sealed theorem's call by its proof (`Machine::body`); it forces a call only where its value is asked for, so a proof only passed along is never run. The erased proof is wrapped in `Code::Opened`, and `Session::run` reports the run's openings to the caller's thread with `unseal::observe`. `HEATHER_READ_TRACE=1` on a witness read shows no fallback; `HEATHER_READS=check` agrees (crates/run/tests/sealed.rs, crates/cli/tests/eval.rs). (3) Goal-motive synthesis compares a candidate that misses the scrutinee as written with the scrutinee opened when it is a sealed theorem call (`reduce::unseal_eliminated`, recorded): the match being elaborated is the elimination. The probe passes with a negative control (lib/_tests/std/core/match_sealed_scrutinee_tests.hthr), and with `Nat::le_dec` temporarily a theorem `nat` checks. (2) Declined by design: `unfold`/`body` would hand out the proof where no elimination is stuck on it (not convertible to the call, and unrecorded once copied into a declaration). The refusal now says to `whnf` an elimination of the call, which opens it (tactic_tests.hthr `nine_witness`, `nine_unfolded`). The deciders stay `fn`s on design §7's other grounds.
