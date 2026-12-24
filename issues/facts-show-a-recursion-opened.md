---
title: A fact about a part shows the whole function in place of its name
status: open
labels: [elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
inductive R { A, B(r: R) }
fn D(r: R) → ℕ → Sort { match r { A => λ n => n = 0, B(r) => λ n => ∃ k: ℕ, n = k + 1 ∧ D(r)(k) } }
theorem t(r: R, n: ℕ, h: D(R::B(r))(n)): 0 = 0 { let ⟨k, is, below⟩ := h; ?here }
```

shows

```
below: (match r { A => |m: Nat| m == 0, B(_) with (ih) => |m: Nat| ∃ i: Nat, m == i + 1 ∧ ih(i) })(k)
```

and not `below: D(r, k)`. The two are the same by computing, so proofs go through. But in `lib/std/text/regex` each `left` and `right` of a `Seq` fills the screen with all of `Denotes`,
and `rw(D)` finds nothing to open there. `ground` writes such calls as calls again (`recalled` in `crates/elab-v2-arena/src/tactics/ground/evaluate.rs`). Taking a value apart could do the same.

## Done when

`below` shows as `D(r, k)`, also in a hypothesis that a `match` or `let ⟨…⟩` gives.
