---
title: `omega` doesn't know when two numbers of any kind are equal
status: open
labels: [tactics,classes,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`omega` works with any kind of number since `Natural<N>` ([natural.hthr](../lib/std/num/natural.hthr)), but not with an equality of two of them:

```heather
import std::word;

theorem less<N: Natural>(x, y: N, h: x < y): x + 1 <= y { by omega }                  // checks
theorem same<N: Natural>(x, y: N, h: x.toNat() = y.toNat()): x = y { by omega }       // refused
theorem back<N: Natural>(x, y: N, h: x = y): x.toNat() = y.toNat() { by omega }       // refused
```

On words the last two check, since `Word::equal_if` and `Word::equal_known` are registered.

## Cause

A registered theorem is used where a term occurs, and that term has to say what all parameters are. For the class, the instance is one of them: `x + y` names it, and `x = y` doesn't. So `register omega same;` is refused,
with a message that doesn't say this: "expected a theorem about numbers: `<`, `<=`, `==`, `¬`, `And` and `Or` of them".

## A way to do it

An instance that the term doesn't name is looked for, as everywhere else.

## Until then

`Natural::same(h)` proves the second, and `cong_fn(N.toNat, h)` the third. The binary search in `std::cost::lower_bound` needs neither.

## Done when

`same` and `back` check.
