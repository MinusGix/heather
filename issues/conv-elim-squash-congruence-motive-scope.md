---
title: Instantiate elim_squash's congruence motive in the scope it binds over (the inferred type read a fresh variable for the scrutinee)
status: closed
labels: [kernel,soundness]
area: kernel
created: 2026-12-08
updated: 2026-12-08
---

Conversion's congruence arm for two stuck `elim_squash`
(`Conv::tm_ne_elim_squash`, `crates/kernel/src/conv.rs`) infers the pair's
type `∥M[scrut/z]∥` like every eliminator's arm does, but instantiated the
motive with its two scopes exchanged:

```rust
let e_z = D::push_entry(env, &sq_a, s1);
self.ty(&e_z, m1, m2, d1)?;
let inner = D::inst_ty(self, &e_z, env, m1, std::slice::from_ref(n1))?;
//                           ^^^^  ^^^ home, cur
```

`Dom::inst_ty(home, cur, m, args)` takes the scope `m` binds over and the
(possibly longer) scope the arguments live in. `M` binds over Γ and is
written under `z`; every other arm passes `env, env` for its conclusion. Here
`home` was Γ, z — one binder *deeper* than `cur`.

- **Value domain (the kernel's checker).** `open_ty` read the motive as a
  type of Γ, z with one more binder pending: it weakened the body by one and
  supplied the fresh variable of `e_z` for the binder the motive already had.
  The result was `∥M[z'/z]∥` with `z'` the level-|Γ| variable, and the
  scrutinee substituted for nothing. No panic, no error.
- **Syntax domain (the rewriter, `conv::oracle`).** `id_at` computes
  `cur.len - home.len`, which underflowed: a panic with overflow checks on,
  a wrapped weakening without.

## Reach

The machine reaches the arm on well-typed input: `elim_squash(…; g)` with `g`
a definition is a spine at the glued head `g`, and `Conv::tm_w` compares two
such spines as neutrals before anything asks for their type
(`two_eliminations_stuck_on_one_definition_convert` in
`crates/kernel/tests/squash.rs`). The rewriter does not get there on
well-typed input: its `delta_head_in` has no `ElimSquash` case, so the same
pair is answered by squash irrelevance.

## Consequence

None found, and I do not think there is one today. The inferred type is read
only by a caller that eliminates the neutral further, and the only
eliminators of a squash are `elim_squash` and `unsquash_empty`, whose arms
skip their scrutinees. Every other caller drops it. So the verdict was right
and the wrong type went nowhere.

It was still a wrong answer from a trusted function, of the dangerous kind:
`z'` is the level the *next* binder pushed on Γ receives, so a consumer added
later would have read the motive at a captured variable rather than failed.
And the specification-side checker could not be run over the arm at all.

## Fix

`D::inst_ty(self, env, env, m1, …)`. `Values::inst_ty` / `inst_tm` now
`debug_assert!` that `home` is no longer than `cur`, the check the syntax
domain's subtraction was making by accident; with it both regression tests in
`crates/kernel/tests/squash.rs` fail on the old line in the machine as well as
in the rewriter. The other thirty call sites were read against the same
contract and are in order.

`open_ty` / `open_tm` gained the companion check, that a carrier is never
read in a scope *shorter* than the one it is a type (or term) at. It did not
catch this slip — a motive opened one binder too deep reads there as an
ordinary weakening — and it fires nowhere in the kernel's tests or the fast
lane; it is there for the opposite mistake.

## Left as is

The two domains disagree about whether `elim_squash(…; g)` is δ-stuck on `g`
(values: yes, any spine at a glued head; syntax: no). Nothing of positive type
can wait behind an `elim_squash` — its result is a squash, and a squash flows
only into another squash or, through `unsquash_empty`, into `Empty`, all three
decided by irrelevance — so the difference changes no verdict. Recorded here
in case a later eliminator out of a squash makes it matter.

Found in the review [[kernel-soundness-review]].
