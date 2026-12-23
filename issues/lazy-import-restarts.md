---
title: Load a missing import without elaborating the module again
status: closed
labels: [performance,caching,modules]
area: infrastructure
created: 2026-12-22
updated: 2026-12-22
---

Checking a module from an empty cache elaborated most of it several times. The
lazy importer (`Index::within` in `crates/k1-modules/src/lazy.rs`) loaded the
imports that the tokens of a file suggest, and began the whole file again
whenever elaboration needed another one.

## What it cost

CPU time of `heather check --root lib --cache <empty> <entry>`, user seconds.
Before is commit 5d235eb05. Both builds ran at the same time on one machine,
which was busy. When it was less busy, the new build took 6, 9 and 74 seconds.

| entry | before | after |
|---|---|---|
| `lib/std/std.hthr` | 9.2 | 7.5 |
| `lib/native/entry.hthr` | 28.8 | 11.7 |
| `lib/x86/entry.hthr` | 639 | 95 |

- 72 files of `lib/native` took 347 attempts, and one file took 45 of them.
- Just loading every body that can unfold from the start would still have left
  186 of the 275 restarts there. Those were names that no token shows (`k.read()` is
  `Key::read`) and chains of instance searches, one restart for each link.
- 61 of 558 files of `lib/x86` then failed and were replayed with all imports.
  The importer elaborated structs and instances again from their source, among
  just the names that were loaded, so an operator such as `&` could be unknown.
- `Symbol` was two strings, which were hashed and compared for every constant
  in every imported term.

## Change

- A slot that isn't loaded is *vacant*, in both kernels. Each import has its
  final slot from the start, so a late import renumbers nothing.
- The elaborator asks `Imports` for each name and each instance search, and
  publishes nothing while something it asked for is vacant. The driver fills
  the slot and elaborates just that declaration again.
- Imports come from their checked terms. Only a declaration with default
  arguments is elaborated from source.
- `Symbol` is a pointer to an interned label.

Interfaces, proofs and segments are the same bytes as before for all three
entries.

Bodies that can unfold are now always loaded. In a graph of only functions and
theorems, a segment pins each slot that it loaded. So an edit there also
rechecks a client that reaches the edited definition through another one,
even if the client never unfolded it. That costs a check and never leaves a
stale result. No segment of the three entries is of that kind.

## What still restarts

A module begins again if a declaration with default arguments, the generated
`#omega` helpers or a `grind` rule turn out to be needed late. In the three
entries that is two files, once each: `x86::State::GuestSpace` and
`x86::State::Uintr`, both for the helpers. `Segment::restarts` counts them. The
tests `late_imports_keep_finished_work`, `late_defaults_restart_once` and
`std_facade_opaque_edits` in `crates/k1-modules/tests/project.rs` bound them.

## Log

### 2026-12-22 — class bounds no longer copy the file

The driver elaborates a file one declaration at a time, and expanding a class
bound copied the syntax of the whole file each time (found by the style
session, which has it as `class-bounds-copy-the-file` on its branch). Retrying
a declaration made one more copy. `Module::extend_in_place` now expands in the
driver's own tree and undoes it after each declaration. A file with 800
theorems over a class went from 0.91 to 0.09 CPU seconds, and the time grows
with the size of the file, not its square. The three entries above take the
same time as before, so the copies were not a visible part of their cost.
