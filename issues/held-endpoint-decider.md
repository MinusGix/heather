---
title: Decide by computation that no address has two owners
status: open
labels: [algebra, ownership, lost-in-cutover]
area: mathematics
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-23
---

`Held` in `lib/std/sys/machine/access_frame.hthr` records who holds which
addresses, and with which share. `Held::Valid(f)` says that nowhere more than
one whole is given out. Two owners of the same byte are not valid.

Today that can only be proved by hand. The old library could compute it:
`Held::valid` checked a list of spans and `valid_sound` turned the answer into
a proof. The new `Held` is a function from addresses to shares, so there is
nothing to compute on.

The old check also had a flaw worth fixing on the way. It looked at every
address below the last end, so a buffer at `0x1000` cost 4096 steps.

## What is needed

- A holding as a list of spans with shares, with its reading as a `Held`.
- A check that looks only at the start of each span. The shares at an address
  add up to at most the shares at the largest span start at or below it, so
  checking the starts is enough.
- `valid_sound` and `valid_complete` for it.

## Done when

A holding with a span at `2^20` is decided by evaluation, at a cost that
depends on the number of spans, and three overlapping halves are refused.

Old code: `git show legacy-final-2026-12:lib/std/data/set/held.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/held-endpoint-decider.md`.
