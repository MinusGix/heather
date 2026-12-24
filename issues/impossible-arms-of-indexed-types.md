---
title: `match` asks for arms that an index such as `Cons(x, xs)` rules out
status: open
labels: [elaborator,inductives]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
inductive Le2: List<ℕ> → List<ℕ> → Sort {
    N: Le2(Nil, Nil),
    C(x, y: ℕ, xs, ys: List<ℕ>, r: Le2(xs, ys)): Le2(Cons(x, xs), Cons(y, ys)),
}

theorem no(x: ℕ, xs: List<ℕ>, h: Le2(Cons(x, xs), Nil)): 0 = 1 { match h { N => ?a, C(_, _, _, _, _) => ?b } }
```

An index that is a plain constructor already rules arms out: with `inductive Of: Tag → Sort { OA: Of(A), OB(n: ℕ): Of(B) }`, a match on `h: Of(B)`
needs only the arm for `OB`. Here the index has parts, and it doesn't work.

Neither constructor can give `h`, but both arms are wanted ("missing arm" without them), and what they are given doesn't say that `Cons(x, xs)` would have to be `Nil`. Transitivity needs exactly this: after a `match` on `Le(xs, ys)`, the second proof has an index that is a `Cons`.

`LimbsLe::within` in `lib/std/number/limbs.hthr` compares with a test on two lists instead. [[indexed-families]] has the larger question.

## Done when

`match h { }` proves `no`.
