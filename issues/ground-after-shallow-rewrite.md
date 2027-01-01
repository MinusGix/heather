---
title: Ground can miss a supplied conjunction after an expensive rewrite
status: open
labels: [ground,perf]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## Reproduce

With the imports and definitions below, try the two theorems in separate files with `scripts/capped target/release/heather check --root lib`. Both proofs use only the supplied facts. Looking through the entire context tries to compute `up(1000000)` in an unrelated hypothesis.

```hthr
import std::num::nat;
import std::tactic::ground;

fn up(n: ℕ) → ℕ {
    match n {
        0 => 0,
        k + 1 => up(k) + 1,
    }
}

fn box(n: ℕ) → ℕ { match n { 0 => 1, Succ(k) => k } }
fn one_less(n: ℕ) → ℕ { match n { 0 => 0, Succ(k) => k } }

theorem keep(P, Q: Sort, x, y: ℕ, eq: box(x) = up(4096), h: P ∧ Q, around: up(1000000) = y): P {
    by ground(up, eq, h)
}

theorem given_after_rewrite(
    x, y, z, w: ℕ, e: one_less(x) = up(4096),
    pair: up(4096) = y ∧ y = z, around: up(1000000) = w,
): one_less(x) = z {
    by ground(up, e, pair)
}
```

## 🔴 ALSO FAILING ON MASTER

On `1ab363b1e600165c73351bb27f336e1a42542938` both checks failed (2 of 2) with an elaboration depth error. I included only the relevant helper in each file.

On that same master, `scripts/capped target/release/heather replay --fuel 100000000` reached the limit in 1 of 894 entries of the file for `given_after_rewrite` from `f51f8db12`. Replacing `up(k) + 1` with `Succ(up(k))` let the small kernel check all 894 entries. This second limit occurs in a proof that uses `4096` for `up(4096)` in the projections of the pair.

With `1000000` in place of `4096` in the second example and `pair: up(1000000) = y ∧ (y = up(1000000) ∧ y = z)`, the checker on `1ab363b1e600165c73351bb27f336e1a42542938` reached its elaboration depth limit (1 of 1). The middle equation adds a cycle to the path.

## Wave A regression

Both checked at `f51f8db12`. The limit on retrying expensive rewrites at `fedc95fe3` again led to two depth errors. The initial rewrite attempt has only the equation, so running out of fuel there says little about what a conjunction can prove.

## Progress

After an exhausted trial, `ground` now compares the number of concrete equations it tried with the number of facts available for the next search. With the additional fact both examples check again. The fast kernel replayed both files, 894 entries apiece. The small kernel replayed all of `keep`. The proof of `given_after_rewrite` still has the same bytes as at `f51f8db12`, including the costly projection.

All 18 tests passed with `scripts/test --release -p heather-k1-cli --test ground`. The regression test also removes `y = z` and checks that the tactic refuses the resulting goal.
