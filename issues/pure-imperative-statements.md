---
title: Leave a loop or a function early, and ranges a..b
status: open
labels: [frontend, syntax, elaboration, ergonomics, lost-in-cutover]
area: language
milestone: [lang-sequencing]
created: 2026-10-31
updated: 2026-12-24
---

Searching a list is the most ordinary loop there is, and it can't be written:

```heather
fn find(xs: List<u8>, c: u8) → Option<u64> {
    let mut i: u64 = 0;
    for x in xs {
        if x == c { return Some(i); }
        i := i + 1;
    }
    None
}
```

```text
error: use a block tail expression instead of return
```

The old toolchain took it. Today `let mut`, `:=`, `+=`, fields (`q.a := 3`), `if` without `else`,
loops in loops, `for` over a list or up to a number, and `while` with `decreases` all work. What
doesn't:

| Missing | Message today | Before |
| --- | --- | --- |
| `return` in a loop, or before the end of a function | "use a block tail expression instead of return" | worked, but for `return` in a nested loop |
| `break` | "expected an `if` statement" | worked |
| `continue` | "expected an `if` statement" | worked |
| `for i in a..b` | "unknown name `..`" | worked |
| a part of a list: `xs[lo..hi]`, `xs[lo..]` | "unknown name `..`" | worked |
| `i &= 7`, `i \|= 1`, `i ⊕= x` (`+=`, `-=`, `*=` work) | "expected expression, found `=`" | worked |
| a name for a loop, to leave the outer one | "expected expression, found `'`" | was planned |
| `for (i, x) in xs`, with the place | "expected \|, found `in`" | not there |
| `while let Some(v) = next(&mut it)` | "expected expression, found `let`" | not there |
| `while … fuel n`, for a loop whose end isn't proved | "expected {, found `fuel`" | was planned |

## What should happen

- All of these work in a pure function. An early `return` skips the rest of the function.
- `while let` stops when the pattern doesn't match, as the existing `if let` chooses.
- The two messages about `break` and `continue` outside a loop say so.
- **A theorem about such a loop is as short as about one without.** `break` and `return` are a third
  way for a round to end, beside "again" and "the test failed". `Loop` already has a result type
  apart from its state (`lib/std/core/loop.hthr`), so the rules stay the same.
- `xs[lo..hi]` is `window` of the library, with its bound found like the one for `xs[i]`.
- After `for i in a..b` the body knows `a <= i` and `i < b`.
- The reader makes one jump from an early exit, with no flag that is set and tested again.
- In a block over another type with `let x <- e;`, loops work too, and an early exit leaves the block.

## From the audit of 2026-12-24

- Files of the old library, tests included: 34 with `break;`, 3 with `continue;`, and 52 with one of these or `return`.

## Done when

`find` above checks, a theorem says that its answer is the first place of `c`, `by read` makes
code for it with one test for the byte, and `for i in 1..n` and `xs[2..]` check.

## What it assumes from elsewhere

- **[[question-mark-leaves-early]]** owns `e?`. **[[loop-invariant-in-source-k1]]** owns facts that stay true in a loop.
- **[[rt-several-written-spans]]** owns lending a part to a function that changes it.

The old rules and their reasons: `docs/language/sequencing-surface-design.md` (§15 and §17 to §22).

The text before the move to K1: `git show legacy-final-2026-12:issues/pure-imperative-statements.md`.
