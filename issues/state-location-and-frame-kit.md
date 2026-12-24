---
title: Say that a step changes only certain places
status: open
labels: [stdlib,logic,semantics,design]
area: heather-in-heather
created: 2026-08-25
updated: 2026-12-23
---

A specification that updates one field of a large state has to say that
everything else stays the same. Without a common way to say it, every machine
or interpreter writes its own lemmas "the other fields are unchanged".

Much of this is there. `lib/std/sys/machine/location.hthr` has places that can
be read and written, with the get-put, put-get and put-put laws and
composition. `path.hthr` has places that may be missing, and `PathApart` for
two that don't meet. `footprint_frame.hthr` and `access_frame.hthr` say the
same for memory.

## What is missing

- One statement over a relation between two states: "this step changes at most
  these places", with a rule for doing one step after another.
- Two slices of the same field that overlap. Swapping writes to them must
  fail, or ask for the exact side condition.
- One lemma for "write here, read there" for any store whose keys can be
  compared. A survey counted about 265 uses of such laws over five kinds of
  store, each with its own copy. Today's `nat_map` and `assoc`, and the
  x86 model's registers, again have their own.
- A stack, or another structure, held in memory: a relation that says "this
  pointer and this memory hold this `BoundedList`", with push and pop carried
  over. `lib/std/data/list/bounded.hthr` has the list side.
  `docs/native/compiler-design.md` §6 has the general form (a representation is
  a relation between what is stored and what it means).

## Done when

A nested record, two separate fields, two overlapping slices and a bounded
stack in memory go through the same few theorems.

The text before the move to K1: `git show legacy-final-2026-12:issues/state-location-and-frame-kit.md`.

## From merged issues

- [[finite-trapping-stack]]: The first round chose one bounded list for all uses: a capacity, a list and a hidden proof that it fits. A separate `Stack` type was refused, because a list used only through push and pop is a stack. Growing storage is a client of this, not a case of `push`.
