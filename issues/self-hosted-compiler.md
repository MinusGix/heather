---
title: The compiler compiles itself
status: open
labels: [native,self-hosting,performance]
area: heather-in-heather
milestone: [nc-itself]
created: 2026-10-31
updated: 2026-12-24
---

The compiler in `lib/native` is an ordinary Heather function, and the kernel runs it: each compiled
routine is a theorem that `compile` gives these bytes. That works for small routines only. A theorem
gets 10 million steps, and compiling takes about 40,000 for each byte of machine code, so the limit is
near 250 bytes. `lower_bound`, a search in a sorted table, is 451 bytes and already too much.

The way out is that the compiler compiles itself (`docs/native/compiler-design.md` §12):

1. The kernel runs the compiler on small routines. This is today.
2. The compiler compiles its own passes, piece by piece.
3. The compiled compiler runs, and its theorem says that what it writes is right. Nothing has to be
   evaluated in the kernel any more.

Step 3 is for tactics too. The old library had two solvers as compiled functions over one buffer of words: equality
reasoning and linear arithmetic, each writing down the proof that it found
(`git show legacy-final-2026-12:lib/native/solver/cc_native.hthr`, and `cutsat_native.hthr` beside it). Their
theorems said that the code does what the source says, and not that the solver is right. That was enough, because the proof is
checked. Today `lib/std/tactic` has such solvers as ordinary functions, and the kernel evaluates them.

Until then, compiling in parts, with one theorem for each, would move the limit
([[native-function-emission-in-parts]]).

What the compiler needs before it can compile itself: calls ([[x86-calls-stack-frames]]), trees and
lists in memory, tables, and memory that it can ask for.

The other half is `lib/k1`, Heather's checker in Heather. Running it as a native program that checks
itself is the milestone `self-compiler` (`docs/kernel/k1-self-hosting-plan.md`).

## Done when

The compiled compiler compiles `lib/native/examples` and gives the same bytes as the evaluated one.

The text before the move to K1: `git show legacy-final-2026-12:issues/self-hosted-compiler.md`.

## From merged issues

- [[linked-assembly-bootstrap]]: A program must not need a file that only it can write: a bad merge of the old generated assembly stopped the build of the command that would have written it again. Keep a way to build without the generated code, and let the error name it.
