---
title: A choice in place of a jump forgets what the test said about its arms
status: open
labels: [native, perf]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

```
fn small_low_byte(x, y: u64) → u64 {
    if x < 100 {
        if y < 100 { (x + y) & 255 } else { 0 }
    } else { 0 }
}
```

With jumps, the optimizer leaves out `& 255`, since both words are below 100 there. [A choice](../docs/native/compiler-design.md#a-choice-in-place-of-a-jump) computes `(x + y) & 255` before anybody has tested,
so the `&` stays. That is one instruction more for two jumps less. `heather build --missing-facts` also says that `(x + y) <= 255` isn't known, though the source tests more than that.

## Why

`with_choices` runs before the walk (`one_round` in `lib/native/optimize/rounds.hthr`). It can't run after it, for two reasons:

- the walk copies what follows a test into both arms, and then they no longer go to one label
- the rules have to see the chosen words. In `add_big` they turn 44 operations into 24

## What could be done

Let the walk do it. When it comes to a test whose arms are straight and cheap, it writes both arms with what the test says, as it does today for a branch, reads the result back as straight code, and goes on
with that in the graph outside. The arms are at most 4 operations, so writing them twice costs little. `straight.hthr` and its theorem stay as they are.
