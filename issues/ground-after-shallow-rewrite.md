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

A different case has no path to the goal. In the second example keep `4096`, replace `y = z` by `y = x` and set `around: up(0) = w`. The assumptions contradict each other, since they say that 4096 is its own predecessor. Master `1ab363b1e600165c73351bb27f336e1a42542938` and Wave A produced identical wire bytes. On master `scripts/capped target/release/heather replay --fuel 5000000` left one entry out of 894 unfinished, the proof of the contradiction. The shortcut below only proves goals connected by the equations.

## Wave A regression

Both checked at `f51f8db12`. The limit on retrying expensive rewrites at `fedc95fe3` again led to two depth errors. The initial rewrite attempt has only the equation, so running out of fuel there says little about what a conjunction can prove.

## Progress

After an exhausted trial, `ground` now compares the number of concrete equations it tried with the number of facts available for the next search. With the additional fact both examples check again. The fast kernel replayed both files, 894 entries apiece. The small kernel replayed all of `keep`. The proof of `given_after_rewrite` still has the same bytes as at `f51f8db12`, including the costly projection.

All 18 tests passed with `scripts/test --release -p heather-k1-cli --test ground`. The regression test also removes `y = z` and checks that the tactic refuses the resulting goal.

## Following a path through the pair

Reading the equations in the conjunction before reducing their endpoints lets the [equality graph](../crates/elab-v2-arena/src/tactics/ground/links.rs) build the proof directly. For `given_after_rewrite`, elaboration fell from 135,325 to 411 steps, fast checking from 17,063 to 359 and the wire declaration from 860 to 648 bytes. With `up(1000000)` in the path it took 405 and 355 steps respectively. The small kernel used 560 steps for the theorem at either size, and 768 for the nested cycle. It replayed all 894 entries in each of the three files at five million steps. Replacing the last equation by `y = y` still gave `ground: can't prove`.
