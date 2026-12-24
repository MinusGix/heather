---
title: rw talks about ≈ in a goal on ℕ once std::algebra::ring::naturals is imported
status: open
labels: [tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

With a proof in the way, `rw` says what would have to change:

```heather
import std::num;

fn get(n, i: Nat, h: i < n) → Nat { n }
theorem t(n, i, j: Nat, same: i = j, h: i < n, hj: j < n): get(n, i, h) = n { rw(same); Refl() }
```

> rw can't change `i` to `j` here: `h` in the goal is about `i`, and would have to change too

With `import std::algebra::ring::naturals;` added, which nothing here uses, it is

> rw can't change `i` to `j` here: `h` in the goal is about `i`. With a new proof the value is only `≈` the old one, and no theorem says that `get(n, i, h) == n` respects that

Now `ℕ` has a `Setoid`, so `equation_as_same` in `crates/elab-v2-arena/src/tactics/step.rs` tries the way along `≈`. But `≈` on `ℕ` is `=`, so this can't help, and the message talks about something that the reader hasn't written.

Tried on 373300bee. `rw_says_which_proof_it_lacks` in `crates/k1-cli/tests/division.rs` tests the first message, and it failed on `claude/matrices` for as long as `std::algebra::field` imported the semiring of `ℕ`.

Done when both files give the first message: where `≈` is `=`, the way along `≈` isn't tried.
