---
title: Allow destructuring patterns in have bindings
status: open
labels: [language,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-08
updated: 2026-12-23
---

Large proofs routinely unpack existential and conjunction lemma results (`∃ x, P(x) ∧ Q(x) ∧ R(x)`). Today there are two unsatisfactory choices:

1. `let ⟨x, p, q, r⟩ = lemma(…);` (`elaborate_record_let` in `crates/elab/src/statements.rs`) expands `lemma(…)` as a `let` alias into every projected component, duplicating the call term at each projection and at every subsequent use ([[proof-let-substitution-cost]]).
2. `have` only accepts a single identifier (`have h = e;`, `docs/language/have-design.md` §2). Even writing `have h = lemma(…); let ⟨x, p, q, r⟩ = h;` requires inventing a throwaway name `h` and still aliases each component projection rather than sharing it opaquely.

As a result, large proof files avoid `let ⟨…⟩` altogether and spell out multi-line projection ladders (e.g. `lib/lang/ownership/sound_call.hthr:229-234`, across ~18k `.witness`/`.proof` and ~1.9k `.right.right.right` projections in `lib/`):

```heather
have ex_e = r_pl(ev_l);
let e0 = ex_e.witness;
have me0_v = ex_e.proof.left;
have ee0_l = ex_e.proof.right.left;
have r_e0 = ex_e.proof.right.right.left;
have eq_pl = ex_e.proof.right.right.right;
```

This also blocks linting `.witness`/`.proof`/`.left`/`.right` ladders toward destructuring without causing false positives or term-size regressions in `have`-heavy proofs.

## Done on 2026-12-23

`have ⟨a, b, c⟩ := e;` works in K1. The value is checked once, under a name that
source text can't use, and the parts are those of that name. `Bracket::cut` in
`lib/std/analysis/closed_interval.hthr` is the first use: the small kernel went from
358 to 84 million steps for it. `{ f, g }` and `(a, b)` are still open.

## Proposal

Allow `let`'s irrefutable destructuring patterns on `have`:

- `have ⟨a, b, c⟩ = e;` (flattening right-nested `∃`/`∧`/`Pair`/`Iff`/records, matching `let ⟨…⟩`),
- `have { f, g } = e;` (named record destructuring),
- `have (a, b) = e;` (return-tuple destructuring).

Lowering: bind `e` once as an opaque β-redex (so `e` is checked and evaluated once), and bind each extracted component (opaquely for proof components or uniformly as β-redexes, noting whether data witnesses in `∃` should stay transparent or opaque — `docs/language/have-design.md` §3).

## What it assumes from elsewhere

- **[[proof-let-substitution-cost]]** owns `have`'s β-redex lowering (`Stmt::Let { opaque: true }`). Assumed here: opaque block bindings remain checking-transparent.
- **[[exists-chain-projection-types-copied]]** owns projection-type growth across chained `∃` projections.
