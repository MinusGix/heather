---
title: A loop with a known number of rounds inside another loop is run by the elaborator
status: open
labels: [elaborator,surface,performance]
area: surface-elaborator
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import std::num;

fn grid(n: u64) → u64 {
    let mut sum: u64 := 0;
    for i in n {
        let mut j: u64 := 0;
        while j < 64 {
            sum := sum + 1;
            j := j + 1;
        }
    }
    sum
}
```

```
error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
    for i in n {
```

| Inner loop | |
| --- | --- |
| to 2 | checks in 0.20 s |
| to 4 | checks in 0.25 s |
| to 8, 16, 64 or 1,000,000 | exceeds the limit |
| to `m`, a parameter | checks in 0.17 s |
| to 64, beginning at a parameter | checks in 0.16 s |
| to 64, without the loop around it | checks |
| to 64, which only counts `j` | checks |
| `for j in (64: u64)` in place of `while` | checks |

So the start and the end have to be known, and the loop has to change something from outside. Then the elaborator seems to run it, and each round doubles the work. The outer loop can be a `while` too, and `decreases` doesn't help.

The same function with the inner loop as a function of its own checks. `Pages::draw` in [pages.hthr](../lib/std/memory/heap/pages.hthr) is one, and called in a loop for all classes it makes `heather build` say "the kernel reached its nesting limit before it could decide this declaration" ([[heap-functions-too-large-to-compile]]).

**Done when** the function above checks, and the time doesn't depend on the number.
