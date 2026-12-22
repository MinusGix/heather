---
title: A `decreases` function cannot have a plain `if` as its body
status: closed
labels: [elaborator,recursion,native]
created: 2026-12-22
updated: 2026-12-22
area: language
---

With a measure, a plain `if` as the body is refused:

    import std::core;
    fn tally(i, s: Nat) → Nat decreases i { if 0 < i { tally(i - 1, s + i) } else { s } }

The message is `expected List, Option or Bool`, at the whole body. `if i == 0 { … }` fails the
same way. A `match` on `i` works, and so does the same loop written with `while`.

This is the most natural way to write a counting loop, and the new native compiler's reader
starts from such functions ([design](../docs/native/compiler-design.md) §5). The branch should
give each arm the fact that was tested, so that `i - 1 < i` can be proved.

Related: [[while-to-library-loop]], [[decreases-type-parameter]].

## Log

- 2026-12-22: Fixed. Each arm of an `if`, `&&`, `||`, `!` or `else if` gets what its test says as hypotheses, for a Bool, a decidable proposition or a Nat test (`crates/elab-v2-arena/src/condition.rs`, `lib/std/core/condition.hthr`). `examples/first-steps/recursion.hthr` has the cases.
