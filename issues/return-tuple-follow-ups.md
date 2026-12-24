---
title: Give back a part of an argument without copying, and name the parts of a result
status: open
labels: [surface, ownership, lost-in-cutover]
area: heather-in-heather
milestone: [lang-sequencing, nc-ownership]
created: 2026-12-01
updated: 2026-12-24
---

A parser finds a word in a line. The natural answer is *that part of the line*, with
no copy. The old toolchain had it, and gave the two bounds beside it:

```heather
fn next_word(line: &List<u8>, at: u64) → (lo: u64, hi: u64, f: &{line[lo..hi]} List<u8>)
```

Today three things are missing:

- `&List<u8>` as a parameter: "unknown name `&`". A plain parameter means the same in
  [the new design](../docs/language/ownership-k1-design.md), so this one isn't needed again.
- **Names for the parts of a result.** `→ (lo: u64, hi: u64)` says "expected type".
  `→ Pair<u64, u64>` works, and `let (lo, hi) = e;` takes it apart, but the caller
  and each theorem have to remember which is which.
- **A result that is a part of an argument.** `by read` accepts a function that gives
  back `xs` itself. For a part of it one returns the two bounds, and the caller takes the part.

The new design gives up results that point into an argument, at first (§9): about ten
of the 25 bugs of the old check were about them. Its question 41 asks whether a
function may return what it was only lent. The bounds are the way to write it until then.

## From the audit of 2026-12-24

- 21 files of the old library named the parts of a result. The code is `git show legacy-final-2026-12:crates/elab/src/return_tuples.rs`.

## Done when

- `→ (lo: u64, hi: u64)` works: the result has fields `lo` and `hi`, `(a, b)` makes it,
  and a theorem can say `(next_word(line, 0)).hi <= len(line)`. The compiled function
  returns two registers.
- Minus has answered question 41, and what it decides about views is written here or in
  the design. If views come back, the old bugs about them come back as tests.

## What it assumes from elsewhere

- **[[rt-several-written-spans]]** owns lending a part to a call.

The old notation is described in `git show legacy-final-2026-12:docs/language/sequencing-surface-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/return-tuple-follow-ups.md`.
