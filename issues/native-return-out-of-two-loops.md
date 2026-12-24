---
title: The compiler can't read a `return` out of two loops if the function is lent a thing
status: open
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn find(out: &mut Output, t, s: List<u8>) → Option<u8> {
    for a in t {
        for b in s {
            if a = b { return Some(a); }
        }
    }
    None
}
```

> `read` can't make code for `v11`: this is matched on, but it is not there at run time

Out of one loop it works since 24 December 2026, and out of two if the function is lent nothing.

**Why.** What a loop gives says whether the function goes on, `Leaving<S, T>`, and here `T` has the output in it. The loop around it gets that inside of another `Leaving`. A choice with a thing in it has no place in registers, so each way out has to go at once where it leads. For a match on a match, `inward` (`crates/elab-v2-arena/src/tactics/read/choice.rs`) does that by moving the outer match into the arms of the inner one. What is matched on here is a loop.

**A way.** Labels for constructors in constructors: `split` makes one for `Leave(Stay(…))` and one for `Leave(Leave(…))`, where today it makes one for `Leave(…)` and loses what is in it. Then `inward` isn't needed either.

**Until then** put the inner loop into a function of its own with a `native` of its own.
