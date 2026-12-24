---
title: A goal shows the operation of a class as `#2239(…)`
status: closed
labels: [diagnostics,display,classes]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

After a definition for any class is unfolded at a type, the goal has a number where the operation was:

```heather
import std::core;
class Has<A> { get: A → Nat }
struct U { n: Nat }
instance Has<U> { get := λ _ => 0 }
fn all<A: Has>(a: A) → Nat { A.get(a) }
theorem use(u, w: U): all(u) = all(w) + 1 { rw(all); ? }
```

    goal: #2239(U, $instance2243, u) == #2239(U, $instance2243, w) + 1

With a type parameter it prints `$bound.text(out)`, which can't be typed either.

## Done when

The goal says `U.get(u) == U.get(w) + 1`, and `W.text(out)` for a parameter. [[class-operations-of-a-named-type]] would make the first one something that one can write.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].

## Log
- 2026-12-24: **Done.** The goal says `U.get(u) == U.get(w) + 1`, and `A.get(a)` for a parameter whose class needs another one. A type with arguments is shown as in `List<U>.get(us)`. The tests are in `crates/k1-cli/tests/goals.rs`.
