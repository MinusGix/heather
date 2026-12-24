---
title: Search small programs for one that the ownership check accepts wrongly
status: open
labels: [ownership, library, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-11-26
updated: 2026-12-24
---

Before the old ownership check was proved, a program tested it. It built all small
programs up to a size, kept those that the check accepted, ran them on a machine
with real memory and compared the result. It found five bugs at the places where
two branches meet, before the proof did. After the repairs, 559,119 accepted
programs in 1,267,120 runs had no failure. Nothing like it exists today.

[The new design](../docs/language/ownership-k1-design.md) has a check and a proof
for whole buffers, and doesn't need the search there. Its step 5 is new ground: parts of a
buffer (`xs.split(m)`), an element that is lent (`&mut xs[i]`), and two at once
with `i ≠ j`. Most of the old bugs were about parts.

## What to build

A Heather function that lists the small programs of the compiler's language with
one or two buffers, a split, a join and a loop, and runs `check` and the machine of
[`owning.hthr`](../examples/compiler-sketch/owning.hthr) on each. It prints the
first program that the check accepts and the machine gets wrong.

Test the test first: remove one condition of the check at a time, and see that the
search finds a program each time. The old one found all ten of its planted bugs.
One of the programs that it needed was small and unusual: a function
`keep(x, y, z) = x`, which reads two of its arguments nowhere.

## Done when

The search runs in under a minute, finds every planted bug, and finds nothing in
the check with parts. It runs before the proof for parts is written.

## What it assumes from elsewhere

- **[[ownership-checker]]** owns the check and its rules.

The old search is `git show legacy-final-2026-12:lib/lang/ownership/oracle.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/ownership-soundness-oracle.md`.

## From merged issues

- [[holds-bytes-enum-payload]]: The old check said that a value with several constructors never shares memory with a buffer, although a constructor can hold a buffer: `enum Piece { Whole(xs: List<u8>), Nothing }`. Whether a program could use this was never found out. When the new compiler takes such values, a program that keeps `Whole(xs)`, changes `xs` and then reads the old contents has to be refused.
