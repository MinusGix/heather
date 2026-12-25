---
title: A loop that takes a search can't become a routine, so a program with a fixed pattern needs five lines by hand
status: open
labels: [native,ergonomics]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

A program that prints the lines with a match of a fixed pattern could be this:

```heather
fn wanted → Pattern { Pattern::of("\\btheorem\\b").utf8() }

let copied := copy_lines_of(wanted.search(Refl()), &mut disk, name, &mut noted);
```

It is refused:

> cannot compile main: the kernel has to run the compiler for the proof, and `start` takes more than the 100 million steps that one proof may take. Split the function into shorter ones

`heather build` looks for a function to cut out of `main`, and the loop `copy_lines` would be the right one. But it takes the search, a `LineSearch`, which has functions in it. No register holds one, so `Native(copy_lines<LineFile, Noted<Output>>)` can't be read, and nothing else is left to try. That search for a routine takes five minutes before the message comes.

**What one has to write,** and then the program builds in a minute:

```heather
fn copy_wanted(from: &mut LineFile, to: &mut Noted<Output>) → Result<Unit, CopyError> { copy_lines(wanted.search(Refl()), &mut from, &mut to) }

theorem copies_wanted(from: LineFile, to: Noted<Output>): copy_lines(wanted.search(Refl()), from, to) = copy_wanted(from, to) { Refl() }

fn copy_wanted::native → Native(copy_wanted) { by read }

register native copy_wanted::native;

register native copies_wanted;
```

[native/lines.hthr](../lib/native/lines.hthr) has the same for `hgrep`, by hand (`LineFile::copy_with`).

## What should happen

[A generic function is a routine for each list of types that it is called with](routines-for-generic-functions.md). In the same way, a function could be a routine for each closed argument that no register holds. In `copy_lines(wanted.search(Refl()), from, to)` the first argument has no variable in it, so it is known when compiling, as a type is. `given_types` in [given.rs](../crates/elab-v2-arena/src/given.rs) finds the types of each call in the elaborated term, and it stops at the first value.

**What makes it harder than types:** the argument has to be written into the module of the chosen routines as a term that means the same there, and a proof like `Refl()` stands in it. An equation that names the call, as above, avoids that, if a routine could be registered by its term.

## Done when

The program at the top builds, and `LineFile::copy_with` with its equation is gone from `lib/native/lines.hthr`, unless `hgrep` needs it for a word that is only known when it runs.
