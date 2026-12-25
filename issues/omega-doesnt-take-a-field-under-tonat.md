---
title: omega doesn't take the field of a written-out struct under toNat
status: closed
labels: [tactics,omega]
area: tactics
created: 2026-12-24
updated: 2026-12-25
---

`omega` takes the field of a struct that is written out, but not if `toNat` stands around it. Then the field is a number that it knows nothing about:

```heather
import std::std;
import std::word;

theorem in_front(a: u64, b: ℕ, h: a.toNat() < 100, g: 101 < b): (a + 1).toNat() < b { by omega }            // proved
theorem of_a_pair(a: u64, b: ℕ, h: a.toNat() < 100, g: 101 < b): (a + 1, a).fst.toNat() < b { by omega }     // refused
```

    omega: counterexample to (a + 1, a).fst.toNat() < b [(a + 1, a).fst.toNat() = 102, b = 102, a.toNat() = 0]

**Where it comes up:** a loop whose state is a number with a fact about it. The check that the loop ends asks for exactly this, and nobody can write it in another way:

```heather
struct Place(n: ℕ) { at: u64, low: at.toNat() <= n }

fn to_the_end(n: ℕ, from: Place(n)) → Place(n) {
    let mut p := from;
    while p.at.toNat() < n { p := Place { at: p.at + 1, low: by omega }; }
    p
}
```

    nothing shows that this loop ends: counterexample to n - Place::mk(p.at + 1, …).at.toNat() < n - p.at.toNat()

So a [place in a list](../docs/native/numbers-in-words.md) can be passed and given back, but no loop can walk with one.

## Done when

Both programs check, and a field of a struct that is written out is the same as its value for `omega`, wherever it stands.

## Log

- 2026-12-25: Closed. The goal and the hypotheses get the value of a field wherever a struct or a tuple is written out, before `omega` reads them. `of_a_pair` checks. `to_the_end` is refused rightly: for `n = 2 ^ 64`, `p.at + 1` wraps, and the message says so with these numbers. With `small: n < 2 ^ 64` it checks. Both are in `crates/k1-cli/tests/claims.hthr`.
