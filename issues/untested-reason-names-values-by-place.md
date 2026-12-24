---
title: The reason why a proof isn't tested says @1 where the source has k.xs
status: open
labels: [diagnostics,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

When `heather build` can't test a proof, the reason names the values by their places:

```heather
struct Known { xs: List<u8>, all: xs == [1, 2] }
fn known(k: Known) → u64 { 7 }
```

    known: … (not tested: the field `all`: this proposition has no `Decide` instance, so it can't be tested: @1 == [1, 2])

`@1` should be `k.xs`. For a precondition it is the same, with the parameter's name. The claim is elaborated over a list of plain values (`over_values` in `crates/elab-v2-arena/src/tactics/read/guard.rs`),
and the names of a context are symbols of the file that is being elaborated (`Elab::ctx`). That file is a question to the compiler, which mentions neither `k` nor `xs`.
`Terms::show` has the same limit and says `arg1`.

**Done when** both say what the source says. [[reader-refusal-shows-a-decider]] is another way in which these reasons don't look like the source.
