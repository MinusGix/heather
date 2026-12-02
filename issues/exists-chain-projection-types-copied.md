---
title: A chain of ∃ choices still doubles per level: projection instance arguments are copied as trees
status: closed
labels: [elaboration,performance,proofs]
area: language
created: 2026-12-01
updated: 2026-12-02
---

Residual of [[nested-exists-match-cost]]. A chain of `∃` choices where each
call takes the previous witness (`step(d_{k-1})`) still costs about twice
per level, by `let q = …; q.witness` and by `match` alike: on a synthetic
`step(n): ∃ m: Nat, m = n + 1` chain, sixteen levels took 6.4 s by
projections and 27 s by matches (debug build, 2026-12-01).

Where it goes: the named projection `Exists#proj(A, P, s)` spells the
record's instance arguments, and `P` mentions the previous witness as `s`
does, so `d_k`'s term holds `d_{k-1}` twice. As a DAG that is linear; the
elaborator's walks over an alias's type (`mentions_local`,
`Generalize::dependent_aliases`, substitution into a type whose payload has a
substitution tail) copy it as a tree. Measured in the depth-12 chain:
`ty.mentions_local(scrutinee)` on the newest proof alias alone took 15 ms.

Options: keep the projections' instance arguments shared through
substitution (the kernel's `subst.rs` note that a payload with a tail is
never skippable), or let a match whose motive is constant bind its fields
as locals behind one shared projection.

## Log

- 2026-12-02: Fixed and measured; closing.

  **Root cause.** `step(q'.witness)` has type `∃ m: Nat, m = q'.witness + 1`,
  so the named projection `Exists#proj(A, P, s)` holds the previous witness
  twice: in the receiver `s` and, shifted under its binder, in `P`'s body. As
  a DAG each link is linear; three places copied or compared it as a tree,
  twice per link:
  - **Elaborator shifts** (`subst.rs`): the shared-node memo lived one call,
    so a second call shifting a value that *contains* the first call's input
    rebuilt that input afresh. Gendefs' hole strengthening (a substitution
    dropping `d` binders, then a shift back to check it) built a fresh copy
    of the hole's subject per instance match.
  - **Conversion** (`conv/dom/values.rs`): `(λm. m = w + 1)(t)` reads `w↑` in
    `ρ, t` where the other side reads `w` in `ρ`; the closures were compared
    structurally, once per path to each witness.
  - **Typing memo** (`typing.rs`): the λ rule pushed a fresh `Γ, x : A` per
    check, and the memo is keyed by Γ's identity, so a shared `λ` met on two
    paths was judged in two scopes.

  **Fix.**
  - `subst::ShiftMemoScope`, opened per declaration body
    (`elab/src/declarations.rs`): local shifts (and the new inverse
    `unshift_local`) by one amount share one memo across calls. Sound for
    the per-call memo's reason — a shift's result is a function of the node,
    the amount and the depths (`Depths` is in the key); each entry keeps its
    key alive, so no address is reused; debug builds re-walk a sample of hits
    through the same generic memo path. Bounded: at most `SHIFT_MEMO_CAP`
    (2^18) entries over the whole scope (a table past it is dropped), freed
    when the body is done; a failed unshift keeps nothing. Thread-local
    frames, `!Send` guard. Gendefs' strengthening is now `unshift_local`
    (debug-asserted to invert `shift_local`).
  - `weakened_identity` in `tm_identity`: two syntactic closures whose longer
    environment is the shorter extended by `k ≤ 64` entries (prefix by
    identity) and whose longer body is the shorter one shifted past them
    above the pending binders are one value — the weakening lemma at values.
    The check is syntax (`shift_local_above` then `==`), after bounds rule out
    impossible pairs.
  - `Tc::push_lam_entry`: the λ extension interned per gate on (Γ identity,
    domain node, level); it is the same context, built once.
  - Tests: `subst_laws::unshift_and_scoped_shift_memo` (inverse law; scoped
    results equal unscoped ones, a failed strengthening leaks nothing),
    `values.rs::weakened_closure_is_the_same_closure` (positive and negative
    controls), and a 24-link `let`-projection chain in
    `lib/_tests/lang/nested_exists_match_tests.hthr`.

  **Measurements** (release, `--limits dev`, fresh cache dir per run, kernel
  gate ms / evaluator steps; base = `034b8c47b`, the integration branch before
  this round):

  | chain | depth | base gate | base steps | fixed gate | fixed steps |
  |---|---|---|---|---|---|
  | `let` projection | 8 | 3.7 | 1,769 | 1.1 | 119 |
  | | 12 | 98.7 | 26,729 | 3.5 | 119 |
  | | 16 | 2,030 OutOfFuel | 784,824 | 6.7 | 119 |
  | | 24 | 8 GiB rail abort | — | 24.5 | 119 |
  | `match` | 8 | 10.5 | 7,360 | 1.8 | 1,098 |
  | | 12 | 371 | 104,298 | 3.9 | 2,084 |
  | | 16 | 17,096 | 1,106,113 | 10.0 | 3,406 |
  | | 24 | 8 GiB rail abort | — | 34.1 | 7,058 |

  Without the λ-extension interning (everything else in): projection 24 took
  1,338 ms of gate, match 24 2,717 ms and 793,286 steps — so all three parts
  carry weight. `scripts/perf ab` (3 samples, base vs fixed binaries; quick
  corpus less `examples/x86-native/levels.hthr`, whose certificate run is
  too heavy for the box): `local_subst_nodes` -5% to -12.5%,
  `subst_memo_hits` +2% to +65%, `eval_steps` -1.5%, `typing_memo_hits`
  within ±2.3%; kernel_gate "no change" on `omega` and `calc_parser`, -9%
  "separate" on `nat`; walls within the spread; max RSS +0.1% to +2%.

  **Remainder (decision, no owner needed).** The fixed chains are polynomial,
  not linear: gate time by projections grows roughly cubically (an earlier
  run measured ~108 ms at depth 32) with evaluator steps constant at 119, so
  what is left is syntactic walks (`==`, bounds) over the growing witness
  terms, not doubling. Nothing in the library is near those depths; reopen
  with a profile if a real proof hits it.
