---
title: The everyday names without an import, and import std
status: open
labels: [modules, stdlib, ergonomics, design, lost-in-cutover]
area: language
created: 2026-11-03
updated: 2026-12-24
---

A file that uses `Option`, `List` or `∧` has to import them. Until the move to
the new checker every file had the everyday names without an import, as Minus
decided in November 2026, and `import std;` gave the rest.

Today:

```heather
fn f(x: Option<Nat>) → Bool { true }
```

```
error: unexpected primitive arguments
```

The message doesn't mention `Option` or an import. For `∧` it does better:
``  `∧` needs `And` from `std::core::logic`  ``. And `import std;` says
``cannot import std … Did you mean `std::std`?``. That file,
`lib/std/std.hthr`, holds a few checks of the data library and isn't meant for
users.

## What was decided, and should come back

- One short file lists the everyday names: `Bool`, `Option`, `List`, `Pair`, the
  logical connectives, the common classes, and the common functions of these
  types. A list of names, not whole files, so that not every `le_trans`
  becomes a bare name.
- Every file has it without an import, except the files it is made of.
- An explicit import of the same thing stays allowed and isn't ambiguous.
- Tactics that need library facts (`ground`, `bv_decide`) find them without
  an import of their own.

`import std;` should give the rest of what a beginner needs: numbers, lists,
maps, algebra and orders. Today that takes `import std::core;`,
`import std::data;`, `import std::num;` and so on. All of `std` together is about
14,800 declarations in 335 files and is checked from the cache in a few
seconds, so say what an import of everything costs on each run.

## Done when

- The example above checks in a file with no import.
- `import std;` works, and Getting Started uses it.
- Import lines in `lib/std` that the common list covers are gone.

[[feature-implicit-module-dependencies]] is about the tactics' own imports. The
old file is `git show legacy-final-2026-12:lib/std/core/common.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/std-prelude-facade.md`.
