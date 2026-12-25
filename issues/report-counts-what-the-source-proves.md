---
title: The optimizer's report names a hypothesis as a saving, and as a test that is left
status: open
labels: [native,optimizer,ergonomics]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

The reader says each hypothesis in the code, so `left: j < 32` becomes a comparison and `known` of it. No machine code comes from either. But the report counts both ([the program](../lib/native/examples/loops.hthr)):

```heather
fn column_sum(xs: List<u32>, j: u64, p: 1024 <= len(xs), left: j < 32) → u32 {
    let mut s = 0;
    for k in(32: u64) { s := s + xs[k * 32 + j]; }
    s
}
```

```text
  did
    loops.hthr:99:21: `k * 32 + j` goes from one round to the next, with a sum in each. That saves about 3 cycles in each round
    loops.hthr:96:64: `j < 32` always holds. That saves about 2 cycles

  is left in a round
    loops.hthr:99:18: `xs[k * 32 + j]` is loaded
    loops.hthr:96:64: `j < 32` is tested
```

The last line of each part is wrong. Nothing was saved, since the comparison was only there for `known`. And nothing tests `j < 32`, least of all in a round.

A program that writes `if Native::proved(h) { … }` had the same before. Now it is every function with such a hypothesis.

## Why

`answer` in [report.hthr](../lib/native/optimize/report.hthr) asks for each operation of a stretch whether the graph knows its result, and it asks at the end of the stretch. There `known` has been learned already.

## What would help

- Leave an operation out if only a `known` uses it, in both lists. The thin pass does the same when it drops them from the final code.
- Or ask before the graph learns from the `known`. Then a hypothesis that follows from another one would still be named, which is no saving either.

[reported.hthr](../lib/native/examples/reported.hthr) has the line of `column_sum` as it is today, with a link to this issue.
