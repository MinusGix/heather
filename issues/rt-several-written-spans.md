---
title: Lend a part of a buffer, and two parts that don't overlap
status: open
labels: [native, runtime, memory, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-11-25
updated: 2026-12-24
---

A merge sort sorts two halves, and a decoder hands a part of a buffer to a helper.
Each needs to lend a *part* of a list. That can't be written today:

```heather
fn f(xs: List<u8>) → List<u8> { xs[1..3] }
```

```text
error: unknown name `..`
```

`&mut` lends a variable or a field of it, so a helper that changes the second half
has to take the whole list with two bounds, and prove that it leaves the rest alone.

## What should happen

```heather
let (a, b) = xs.split(m);        // two buffers, both may be changed
sort(&mut a);
sort(&mut b);
// `xs` is back here: a, then b
```

- Lending a part for reading while another part is changed works as well.
- The parts are apart because of a fact about numbers, such as `hi <= lo'`. `omega`
  finds it, or the caller proves it.
- A read and a write of the same part in one call are refused with a message that
  names both.
- In machine code both parts are addresses into one block. Nothing is copied.
- The theorem says what the whole list is afterwards: the part is replaced, and the
  rest is what it was. [`window.hthr`](../lib/std/data/list/window.hthr) has the laws of such parts.
- A function can take several buffers in any order, some to read and some to change.

This is step 5 in [the design for ownership](../docs/language/ownership-k1-design.md) (§4, "Lending an
element, and two at once"). It is designed, and not in the prototype.

## Done when

Quicksort on two halves compiles and calls itself on parts of one buffer, and
copying from the first half of a buffer into the second is accepted while
overlapping halves are refused.

## What it assumes from elsewhere

- **[[ownership-checker]]** owns the check for whole buffers.
- **[[lending-in-k1]]** owns `&mut xs[i]`. **[[pure-imperative-statements]]** owns the notation `a..b`.

The old toolchain had this (`split_at_mut` with both halves written, 2026-11). See
`git show legacy-final-2026-12:docs/language/ownership-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/rt-several-written-spans.md`.

## From merged issues

- [[ownership-checker-several-objects]]: The check must keep one entry for each buffer in a map, and its cost has to be measured on programs of doubling size. Views stored in data over several statements are given up for now (design §9).
- [[steps-decider-completeness]]: `xs[i].a` and `xs[j].b` are apart for any `i` and `j`, because the fields differ. Asking for `i ≠ j` there would be a needless question. The old test refused to see it.
