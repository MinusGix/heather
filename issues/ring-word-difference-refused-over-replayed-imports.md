---
title: ring: a word difference is refused when its imports are replayed from the cache
status: open
labels: [tactics,cache,regression]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

`ring` proves `(a - b) + b = a` at a machine word when the imports are
elaborated in the run, and is refused when they are replayed from the
cache. Found 2026-12-17 while writing the isa memory lemmas
([[isa-model-platform-assumption]]); it is one concrete, thirty-second
instance of a verdict that depends on the cache, the kind
[[master-pr-lane-red-1b52f37]] §4 records for whole folders.

## Reproduction

`b1.hthr`, three lines:

```
import bool; import logic; import nat; import int; import option; import list; import algebra; import semiring; import ring;
import bitvec; import bitvec_nat; import bitvec_ring;
theorem ring_subtraction(n: Nat, a, b: BitVec(n)): (a - b) + b = a { ring }
```

The statement is `ring_subtraction` of
`lib/_tests/std/bitvec/bitvec_ring_tests.hthr`, with that file's imports.
At master `1b52f37` (no Rust change on the branch it was found on):

| run | verdict |
|---|---|
| `heather check b1.hthr` (no cache) | ok |
| `heather check --cache --cache-dir D b1.hthr`, `D` empty | ok (4372 declarations kernel-checked) |
| the same command again | refused |
| the same with `--expectations` | ok (0 kernel-checked, 19 modules replayed) |
| the same without it, once more | refused |
| `-P inner` over the checkout's own cache | refused |

The refusal:

```
error[elab/type-mismatch]: this has type
  `eval_rel(RAdd(RSub(RAtom(0), RAtom(1)), RAtom(1)), __ring_atoms) ≈ eval_rel(RAtom(0), __ring_atoms)`,
  but `a - b + b = a` is expected here; … unfolds to
  `eval_rel(RAdd(RSub(RAtom(0), RAtom(1)), RAtom(1)), __ring_atoms) = eval_rel(RAtom(0), __ring_atoms)`
  --> b1.hthr:1:37
```

so `eval_rel` of an `RSub` no longer converts to the word's own `-` once
`ring`/`bitvec_ring` come from an image. The span (line 1, column 37, in
the import line) is not the theorem's.

## What is and is not affected

- Refused: every statement tried with a word subtraction: `a - a = 0`,
  `a + 1 - 1 = a`, `x.sub(a.add(1)) = x.sub(a).sub(1)`,
  `(a - 1) * (a + 1) = a * a - 1` at `u8` (the library test's own).
- `a + 0 = a` is accepted over the same replayed imports. No statement
  without a difference was seen refused (that one was tried), so the
  suspect is the `SubtractionLaw` route of
  [[ring-carrier-subtraction-law]].
- The library gate does not see it: it passes `--expectations`, and with
  that flag the second run reports ok with nothing kernel-checked (the
  target's own declarations are taken from the cache, it seems, where
  without the flag they are elaborated again). The inner loop
  (`-P inner`) does see it, as a refusal of a proof that is right.

## Open

- Which part of the replayed image differs (an instance, an unfolding
  hint, the `SubtractionLaw` record's registration). Not looked at.
- Why `--expectations` changes whether the target is elaborated again.
- Whether §4 of [[master-pr-lane-red-1b52f37]] (36 `lib/_tests` modules
  refused when a folder is checked in one run, each fine alone from an
  empty cache) is the same thing: a module elaborated over replayed
  imports. Not established; a second run of one of those modules with
  `--expectations` replays its own image and is ok, and without it the
  module stops at its first expected refusal.
