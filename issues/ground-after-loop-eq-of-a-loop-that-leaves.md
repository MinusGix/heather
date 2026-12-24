---
title: "K1 rejects a proof by `ground` after `rw` with the `loop_eq` of a loop that can leave"
status: open
labels: [tactics, elaborator]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

On `claude/early-return`, at c5b8da96b. Found while `cat` got `?` and `return` ([the design](../docs/language/outside-world-design.md#16-a-write-says-whether-it-worked)).

```heather
import std::core::loop;
import std::core::result;
import std::tactic::ground;

fn put(ts: List<Bool>, f: Nat → Bool → Pair<Result<Unit, Nat>, Nat>, to: &mut Nat) → Result<Unit, Nat> {
    for t in ts {
        let (answer, after) := f(to, t);
        to := after;
        answer?;
    }
    Ok(())
}

theorem next(t: Bool, rest: List<Bool>, f: Nat → Bool → Pair<Result<Unit, Nat>, Nat>, to: Nat): put(Cons(t, rest), f, to) = match f(to, t) {
    (Ok(_), to) => put(rest, f, to),
    (Err(why), to) => (Err(why), to),
} { rw(put, put::loop_eq); by ground }
```

```
error: K1 rejected declaration
```

The kernel says `Mismatch`. So `ground` believes that it has a proof, and the term is wrong.

These check:

- `{ by ground(put, put::loop_eq) }` for the same theorem.
- The same with an `f` that returns only the `Result`, without a pair.
- The same `match` written by hand, without a loop, and a loop that can't leave, on `claude/next`.

## Workaround

`by ground(put, put::loop_eq)`, without the `rw`.

## Done when

The theorem checks as written, or `ground` says that it can't prove it.
