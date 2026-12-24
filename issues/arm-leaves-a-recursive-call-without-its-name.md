---
title: After a step in an arm, the rest of a recursive call shows as a `match`, and no lemma finds it
status: closed
labels: [elaborator,match,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

If an `if` makes a recursive call in the goal take a step ([[match-arm-equation-k1]]), what is left of the call has lost its name, if the function
has `generalizing`. Then neither the next `if` nor a lemma finds it:

```heather
import std::core::condition;
fn count(n, a, b: ℕ) → ℕ {
    match n generalizing (b) {
        0 => 0,
        _ + 1 with (more) => if a <= b { more(b + 1) + 1 } else { more(b + 1) }
    }
}
theorem step(n, a, b: ℕ, h: a <= b): count(Succ(n), a, b) = count(n, a, b + 1) + 1 { Condition::taken(h) }
theorem two(n, a, b: ℕ, soon: a <= b + 1): a <= b ∨ count(Succ(Succ(n)), a, b) = count(n, a, b + 1 + 1) + 1 {
    if now: a <= b { Inl(now) } else {
        rw(step(n, a, b + 1, soon));
        Inr(Refl())
    }
}
```

    error: rw found no `count(Succ(n), a, b + 1)` in the goal
      a <= b ∨ (match Succ(n) { 0 => |_: Nat| 0, Succ(_) with (ih) => |m: Nat| if a <= m { ih(m + 1) + 1 } else { ih(m + 1) } })(b + 1) == …

The goal should say `count(Succ(n), a, b + 1)` there. `if later: a <= b + 1 { … }` instead of the `rw` doesn't take the second step either.
Before the change, a lemma for each of the two steps did it: `rw(skip(Succ(n), a, b, now), step(n, a, b + 1, soon))`.

## Where it was found

`List::close_up_lay` in `lib/std/memory/layout.hthr`, about `lay`. Taking the two conditions in the other order avoids most of it.
`cong(Cons(None), _, _, sym(_, _, lay_first(…)))` does the rest.

## Done when

The example checks, and the goal shows `count(Succ(n), a, b + 1)`.

## Log

- 2026-12-24: What is left of a call has its name back, also if it passes on other arguments, and so do the calls in its arguments (`with_calls` in `crates/elab-v2-arena/src/values.rs`). A test under a function argument, as `home(f(x))` for `(λ x => home(f(x)))(x)`, is recognised too. Tests in `crates/k1-cli/tests/matches.hthr`.
