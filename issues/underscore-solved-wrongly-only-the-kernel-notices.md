---
title: A comparison that waits for a `_` is never made, so only the kernel refuses a wrong proof
status: closed
labels: [elaborator, diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-25
---

The elaborator takes `on(7, 0) == 0` as a proof of `on(5, m) == 0`:

```heather
import std::core;

theorem lets_it_through(on: Nat → Nat → Nat, first: (s: Nat → Nat) → (s(0) == 0 → Unit) → s == s, fives: (m: Nat) → on(5, m) == 0 → Unit): (|_: Nat| on(7, 0)) == (|_: Nat| on(7, 0)) {
    first(_, |is| fives(_, is))
}
```

```
error: type mismatch
theorem lets_it_through(on: Nat → Nat → Nat, …
^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

This error is from the kernel. It has no place, it doesn't say what the two types are, and nothing in it speaks of a `_`. **Nothing wrong gets proved.** But in a long proof one has to search for the arm by hand.

**What happens,** as far as one can see from outside:

1. `is` has the type `?s(0) == 0`, and `fives` wants `on(5, ?m) == 0`. Neither `_` is known yet, so the comparison has to wait.
2. The type of the theorem then says that `?s` is `|_| on(7, 0)`.
3. Now `on(7, 0)` and `on(5, ?m)` could be compared, and they differ. That isn't done, and that `?m` is still open isn't reported either.

**The two neighbours are right,** so it needs both `_`:

| | |
| --- | --- |
| `first(\|_\| on(7, 0), \|is\| fives(_, is))` | refused at `is`: expected `on(5, ?0) == 0`, found `on(7, 0) == 0` |
| `first(_, \|is\| fives(0, is))` | refused at `first(…)` |

**What it should do:** make each comparison that waited once its `_` are known, and give the error of the first neighbour.

## The same order also refuses a right proof

```heather
struct Two {
    a: Nat,
    b: Nat
}

theorem refused(on: Two → Nat, Q: Nat → Sort, first: (s: Two → Nat) → ((p: Two) → s(p) == 0 → Unit) → s == s, fact: (p: Two) → on(p) == 0 → Q(p.b)): (|p: Two| on(Two::mk(0, p.b))) == (|p: Two| on(Two::mk(0, p.b))) {
    first(_, |p, is| {
        have q: Q(p.b) = fact(_, is);
        ()
    })
}
```

`fact(_, is)` gives `Q(?p.b)`, and `Q(p.b)` is wanted. The elaborator guesses `?p := p`, since the fields agree. It has to be `Two::mk(0, p.b)`, which has the same field. The type of the theorem says so, but it is looked at only after the arguments. With `|p| on(Two::mk(0, p.b))` in place of the first `_` it checks.

**What would help:** compare the type that is wanted with that of the call *before* its arguments are read, if that settles a `_`.

## Where it came from

`goes_since` in `lib/native/owning/proofs/things_go_on.hthr` has five arms that call `first_since`. In the one for `repeat` the step has to be written out, because of the second case. With `_` there, only the kernel noticed, because of the first. See also [the place of an error from the kernel](default-kernel-failure-reported-at-declaration.md).

## Done

- **The first case** is refused at `is`, as its neighbour is:

  ```
  error: type mismatch
      first(_, |is| fives(_, is))
                             ^^
  expected: on(5, ?1) == 0
     found: on(7, 0) == 0
  ```

  It was the elaborator that refused it, and not the kernel. The comparison that waited was made once `?s` was known, but nobody knew by then what it was about, so the error came without a place at the start of the declaration. A comparison that waits now keeps its expression and both types.
- **There was one place where a comparison was left to the kernel** and nobody was told: between the parts of a proof, when the last `_` in it gets filled. That is on purpose, since the kernel makes it anyway. It is noted down now, so that a refusal leads to a second reading that compares everything.
- **The second case** checks since a call is read again from the goal (b64cb87f4).

The test is `a_type_that_had_to_wait_is_reported_where_it_is_used` in `crates/k1-cli/tests/diagnostics.rs`.
