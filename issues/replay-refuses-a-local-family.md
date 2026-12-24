---
title: A module fails with "import changed during replay" over a local family of types
status: open
labels: [modules,elaborator]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

`pa.hthr` checks, and no module can import it:

```heather
import std::core::loop;
import std::core::condition;
import std::num::facts;

class C<A> {
    one as 1: A,
    same: A → A → Sort,
    refl: ∀ x: A, same(x, x),
}

fn fp<K: C>(x: K, n: Nat) → K decreases n { if n = 0 { 1 } else { fp(x, n / 2) } }

theorem about<K: C>(x: K, n: Nat): K.same(fp(x, n), fp(x, n)) {
    let c: Nat → Sort := λ n => ∀ x: K, K.same(fp(x, n), fp(x, n));
    let r: c(n) := λ x => K.refl(_);
    r(x)
}
```

```heather
import self::pa;

theorem t<K: C>(x: K, n: Nat): K.same(fp(x, n), fp(x, n)) { K.refl(_) }
```

The second says `cannot build module: ("import changed during replay", Symbol { module: "pa", name: "about" })`. With `have r: ∀ x: K, …` in place of the two `let`s it works. The likely reason is the same as in [[power-on-nat-leaves-a-universe]]: a universe parameter that is only in the proof.

It stopped a `fast_pow` for every semiring, so the one in `lib/std/number/modular.hthr` is for `Mod(n)` only.

## Done when

The second file checks, as a test in `crates/k1-modules`.

## Log

- 2026-12-24: Both files check on `claude/next` at c0f470174. On `master` (4ca446c0e) the second is still refused. I tried only these two files and did not look for the commit that changed it.
