---
title: A chain of nested matches on ∃ results is superlinear in elaboration and in the kernel
status: closed
labels: [elaboration,performance,proofs]
area: language
milestone: [lang-proof-modularity]
created: 2026-10-31
updated: 2026-12-01
---

The product rule of the uniform derivative (`DerivOn::mul`,
`lib/std/analysis/real/real_fn.hthr`) picks eleven moduli in sequence, each from
an `∃` that the previous ones feed. Written as eleven nested
`match … { Exists(d, a) => … }`, the theorem took 120 s to elaborate. The
kernel gate then exhausted the 8 GiB address-space rail, with a stack of
`tm_infer_inner`/`tm_check_inner` frames. The same proof written with
`let a = …;` and `a.witness`/`a.proof` projections checks in about 7 s of
elaboration and is accepted by the kernel. The chain rule has six nested
matches, and it went from about 70 s to 6 s the same way.

```heather
// slow: each arm re-elaborates under the motive of every enclosing match
match hf(e1, p1) { Exists(df, af) => match hg(e3, p3) { Exists(dg, ag) => … } }
// fast
let af = hf(e1, p1); let ag = hg(e3, p3); … af.witness … ag.proof.right(…) …
```

Probably each `match` copies its motive, the expected type of the body
with the scrutinee abstracted, into every arm, and the motive grows with
each enclosing binder. To investigate, take `--timings` over the matched
version (in this issue's history) against the projected one, and look at
the motive sizes. The library's convention until then is projections for
any chain of more than two or three `∃` choices.

## Log

- 2026-12-01: Fixed (commit "A record match's arm aliases the named projections"). The cause was not the motive. A one-constructor arm aliased each binder to the annotated `fst(sndʲ scrut)` walk (`Inductives::elab_arm`). Each annotation carries the remaining spine with the earlier projections substituted in, and a chain whose scrutinees mention the previous match's fields grew the term about fourfold per level. That is the exponent [[theorem-field-projection-oom]] removed from `project_field`. A record with a dependent spine now matches through its named projections (`named_projection`, split out of `project_field`), as `s.witness` does; non-dependent spines keep the walk. Also: the elaborator's read-only "mentions" checks use the memoized `mentions_local` instead of building `abstract_local`. Measured (debug binary): on a synthetic `step(d_{k-1})` chain, depth 10 went from 15.5 s to 0.1 s of elaboration and depth 12 from about 92 s to 0.4 s. On `DerivOn::mul` with all eleven choices matched (`match al { Exists(alw, alp) => … }`, binders used for every witness and proof), the old lowering took 4.5 s, 3.9 s of it in the kernel gate (3.9 M eval steps), and the new one takes 0.43 s (68 K steps), against 0.28 s for the projection version. lib/_tests/lang/nested_exists_match_tests.hthr pins a thirteen-level chain, plus computation, η and a negative control. Split out: what still doubles per level, by projections and matches alike, is [[exists-chain-projection-types-copied]]. Found on the way: rebuilding `Exists(w, p)` at a callee whose type argument is inferred loses an equation in the field's expected type, and in `real_fn` the kernel refuses what the elaborator accepted: [[instantiation-code-drops-id-at-inferred-type-arg]].
