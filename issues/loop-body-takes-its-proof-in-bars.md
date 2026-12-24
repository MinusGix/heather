---
title: The body of a loop gets `i < n` without bars, so two loops need `le_unique`
status: open
labels: [lib,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`Loop::count(m, λ i s h => …)` gives its body a proof `h: i < m`. Two loops, or a loop and a statement about one round,
come with two different ones, and then `one(i, s, h)` isn't `one(i, s, h')`. The proofs go from one to the other by hand,
as in `lib/std/data/lanes/rounds.hthr`:

```heather
theorem same_body<S>({ m: Nat }, one: (i: Nat) → S → i < m → S, { i, k: Nat }, e: i = k, s: S, h: i < m, h': k < m): one(i, s, h) = one(k, s, h') {
    J(λ k _ => ∀ h': k < m, one(i, s, h) = one(k, s, h'), λ h' => cong_fn(one(i, s), le_unique(_, _, h, h')), e)(h')
}
```

`le_unique` occurs on 29 lines of the library outside its definition, 16 of them in `lanes.hthr` and `lanes/`. Others are in
`list/written.hthr`, `core/range.hthr` (`Loop::round_at`), `lib/std/memory` and `lib/x86`. Not all are about loops:
`Buffer::mk(items, room)` and `Fin(val, isLt)` have a bare proof too.

For `xs[i]` the way out was to take the proof in bars ([[any-two-proofs-in-bars]]). It needed few changes, because a proof
without bars can be given where one in bars is wanted, and `omega` reads both.

## Done when

`Loop::count` and the elaborator's `for` give the body `∥i < m∥`, `same_body` is `by ground` or has no use, and the check of
the library takes no longer than before. Not tried yet. The compiler in `lib/native` reads loop bodies, so its rules may change too.
