---
title: Make a test for a statement that is defined by recursion
status: open
labels: [elaboration, library, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A statement about a list or a tree is written by recursion, and then it can't be tested:

```heather
import std::core; import std::num; import std::data;
fn Low(xs: List<Nat>) → Sort { match xs { Nil => Unit, Cons(x, rest) => x < 3 ∧ Low(rest) } }
fn check(xs: List<Nat>) → Bool { if Low(xs) { true } else { false } }
```

```
error: this proposition has no `Decide` instance, so it can't be tested: Low(xs)
```

One writes a second function with the answer as a `Bool`, and two theorems that it agrees with `Low`. In the old checker
`generate decidable(Low);` made the instance from the definition. It stood in 16 places of the old library, and
`docs/kernel/k1-language-cut-list.md` promises that it stays. Today it says "unknown generator".

A name for a statement without recursion works: with `fn Small(n: Nat) → Sort { n = 3 ∨ n = 4 }`, `if Small(n)` checks.

## Wanted

- `generate decidable(Low);` follows the definition: `match` stays a `match`, `∧`, `∨`, `¬` and `→` use their instances, and
  the call for the rest uses the test for the rest.
- If a part can't be tested, the message names that part.
- "unknown generator" lists the ones that exist, with the mark on the call. Today the mark is on the first line of the file.

Equality of one's own types is [[decidable-equality-for-own-types]].

## Done when

`check` above checks after `generate decidable(Low);`, and its result for `[1, 2]` is `true` by `Refl()`.

The old generator is `decidable(F)` in `git show legacy-final-2026-12:lib/std/tactic/derive.hthr`.
