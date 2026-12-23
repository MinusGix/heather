---
title: Get the standalone checker through its entire self-check
reviewed: 2026-12-23
---
## Done when
The tiny standalone checker can check the whole proof of its own correctness in one run, without skipping anything.

## Evidence
The standalone checker was a program made by the old compiler. Its last recorded run got through 8,971 of 9,525 declarations, rejected none and skipped the rest when it ran out of space. Its definition and most of the proofs are ported to `lib/c0`. The program itself can't be built any more.

## Remaining
Build it again, with the new compiler or through C. Let the checker reuse scratch space after each declaration, and prove that nothing it needs later points into the space it just reused.

## Resume
The proof doesn't need the program. In `lib/c0/k0_5_arena.hthr`, state that going back to `n_nodes` keeps all parsed nodes and forgets temporary cache entries, and prove it. Then look at what `lib/c0/README.md` lists as assumed from outside the 21 ported files.

## Handoff
See [[k0-5-whnf-conv-cache-and-fuel]] and Gap A5 in `docs/kernel/trust-and-bootstrap-status.md`. `scripts/k0-5-verify` names the old entry file and doesn't run now. Today's counterpart is the checker in `lib/k1/kernel`, which already checks its own files, so decide first which of the two should become the small program.
