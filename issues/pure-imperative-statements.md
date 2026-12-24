---
title: Ranges a..b, parts of a list, and the other statements that programs miss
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

It works since 2026-12-24, with `return`, `break` and `continue` in every loop, in loops in loops, and in functions that change something through `&mut`
(`crates/k1-cli/tests/leave.hthr`). What is left of this issue are the other rows. Today `let mut`, `:=`, `+=`, fields (`q.a := 3`), `if` without `else`,
loops in loops, `for` over a list or up to a number, and `while` with `decreases` all work. What
doesn't:

| Missing | Message today | Before |
| --- | --- | --- |
| `for i in a..b` | "unknown name `..`" | worked |
| a part of a list: `xs[lo..hi]`, `xs[lo..]` | "unknown name `..`" | worked |
| `i &= 7`, `i \|= 1`, `i ⊕= x` (`+=`, `-=`, `*=` work) | "expected expression, found `=`" | worked |
| a name for a loop, to leave the outer one | "expected expression, found `'`" | was planned |
| `for (i, x) in xs`, with the place | "expected \|, found `in`" | not there |
| `while let Some(v) = next(&mut it)` | "expected expression, found `let`" | not there |
| `while … fuel n`, for a loop whose end isn't proved | "expected {, found `fuel`" | was planned |

## What should happen

- All of these work in a pure function.
- `while let` stops when the pattern doesn't match, as the existing `if let` chooses.
- `xs[lo..hi]` is `window` of the library, with its bound found like the one for `xs[i]`.
- After `for i in a..b` the body knows `a <= i` and `i < b`.
- In a block over another type with `let x <- e;`, loops work too, and an early exit leaves the block.

## From the audit of 2026-12-24

- Files of the old library, tests included: 34 with `break;`, 3 with `continue;`, and 52 with one of these or `return`.

## Done when

`for i in 1..n` and `xs[2..]` check. (`find` above checks and has code, and a theorem in `leave.hthr` says that `c` is at the place that it gives.)

## What it assumes from elsewhere

- **[[question-mark-leaves-early]]** owns `e?`. **[[loop-invariant-in-source-k1]]** owns facts that stay true in a loop.
- **[[rt-several-written-spans]]** owns lending a part to a function that changes it.

The old rules and their reasons: `docs/language/sequencing-surface-design.md` (§15 and §17 to §22).

The text before the move to K1: `git show legacy-final-2026-12:issues/pure-imperative-statements.md`.
