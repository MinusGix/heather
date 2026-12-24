---
title: A function can't call itself by its full name or with a dot
status: closed
labels: [lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Someone writes a function on numbers and calls it in its own body the way everybody else will call it:

```heather
fn Nat::tri(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => Nat::tri(k) + k + 1 } }
```

```text
error: `Nat::tri` is the function that is being declared here. A recursive call is written `tri`
```

`k.tri()` fails with the same message. Only the short name works, `tri(k)`, also when the function is
declared as `Nat::tri`. Inside `namespace Nat { … }` it is the same. The old checker took all three, and its first example in the
README used `k.triangle()` (`git show legacy-final-2026-12:examples/readme/sums.hthr`).

Wanted: in its own body a function has all the names that it has afterwards. This goes for theorems that use
themselves, and for the functions of a `mutual` group.

## Done when

The three forms check, and the terms are the same.

## Log

- 2026-12-24: Done: `tri(k)`, `Nat::tri(k)` and `k.tri()` check, and a function of a group calls another one by its full name (`Rose::total` and `Roses::total` in `crates/k1-cli/tests/together.hthr`). With a dot, only a function that stands above can be called: the message for the other direction says how to write it.
