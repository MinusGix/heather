---
title: The numbers in Ok(if some { 0 } else { 1 }) are taken as ℕ, although a word is expected
status: open
labels: [elaborator, ergonomics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn status(some: Bool) → Result<u8, Error> { Ok(if some { 0 } else { 1 }) }
```

    error: type mismatch
    expected: Result<u8, Error>
       found: Result::<Nat, ?28>

`Ok(0)` is fine there, and so is `if some { Ok(0) } else { Ok(1) }`. The type that is expected of `Ok(…)` says what its argument is, but the `if` is read before that is looked at.

## Done when

The function above checks.
