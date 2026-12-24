---
title: rw(i = j) should change a proof in bars along with the number
status: closed
labels: [tactics,ergonomics,proofs]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

In a goal about `f(i, p)`, where `p` proves `∥i < n∥`, `rw(same)` with `same: i = j` is refused:

```heather
import std::num;

theorem place(n: ℕ, f: (k: ℕ) → ∥k < n∥ → ℕ, i, j: ℕ, same: i = j, p: ∥i < n∥, q: ∥j < n∥): f(i, p) = f(j, q) { rw(same); Refl() }
```

> rw can't change `i` to `j` here: `p` in the goal is about `i`, and would have to change too

For a bare proof this is right. For a proof in bars nothing can go wrong: a proof of `∥j < n∥` comes from `p` and `same`, and which one it is doesn't matter. So `rw` can put that one there.

Today one shows the statement for all proofs, and then `rw` has nothing in the way:

```heather
    have any: ∀ low: ∥i < n∥, f(i, low) = f(j, q) := {
        rw(same);
        λ _ => Refl()
    };
    any(p)
```

[Trial 6](../docs/library/matrices/6-no-junk.hthr) has this once, as `term_same`, and uses it for entries whose column is written in two ways (`beside_assoc`, `below_single`, `find_inverse`).

Done when the theorem at the top checks. See also [[any-two-proofs-in-bars]].

## Done (2026-12-24)

`rw(same)` puts the proof of `∥j < n∥` that comes from `p` and `same` in the place of `p` (`carried` in
`crates/elab-v2-arena/src/tactics/step.rs`). Nobody sees which one it is, since [[any-two-proofs-in-bars]]. A proof
without bars is still refused with the message above. Tests: `moved…` in `crates/k1-cli/tests/bars.hthr`. The helper
`term_same` of trial 6 is gone.

`ground` doesn't do this yet: [[ground-carries-proofs-in-bars]].
