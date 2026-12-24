---
title: ground should take a proof in bars along an equation, as rw does
status: closed
labels: [tactics,ergonomics,proofs]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`ground` uses `i = j` everywhere but in `f(i, p)`, where `p` proves `∥i < n∥`:

```heather
import std::num;
import std::tactic::ground;

theorem place(n: ℕ, f: (k: ℕ) → ∥k < n∥ → ℕ, i, j: ℕ, same: i = j, p: ∥i < n∥, q: ∥j < n∥): f(i, p) = f(j, q) { by ground }
```

> ground: can't prove `f(i, p) == f(j, q)`

`rw(same); Refl()` proves it ([[rw-changes-a-proof-in-bars]]). The same is missing for two values of a structure with a proof
in bars, where `ground` knows that all other fields are equal.

`is_fixed` in `crates/elab-v2-arena/src/tactics/ground.rs` keeps `i` in such a call, since `p` is about it. In its place
`swap_at` can put the proof that comes from `p` along the equation. The difficulty is that this proof mentions `i`, so
the search finds `i` again. A variable can stand for the proof until the branch is done, as `held` does in
`ground/rules.rs`.

Done when the theorem checks.

## Done (2026-12-24)

`swapped_along` in `ground.rs` takes the proof along the equation, and the search doesn't look inside of it, so it doesn't
find `i` again. The values of a structure with a proof in bars are equal too (`small_same` in `bars.hthr`).
