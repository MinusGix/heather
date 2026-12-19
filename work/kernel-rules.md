---
title: Check the rules that only the full Heather kernel supports
reviewed: 2026-12-17
---
## Done when
For a proof about an infinite stream or a piece of quoted code, you can find the exact rules Heather used, see which have been proved sound and try a near miss the kernel must reject.

## Evidence
The small independent checker covers only part of Heather. Several rules the main kernel uses are still spread across design notes. Earlier reviews caught mistakes in terms the usual syntax couldn’t even express.

## Remaining
Start with taking the first item from a stream. Follow the rule through type checking and evaluation, including what happens under a binder. Record where we have a proof and where we have only tests.

## Resume
Take M, out and corec from `docs/kernel/type-theory-ledger.md` §4.2. Match formation, elimination and conversion to the Rust arms and the paper rules. Exercise the same term in two contexts, both shared and unshared.

## Handoff
See [[kernel-soundness-review]], [[metatheory-lemma-sweep]], `docs/kernel/delam-extensions.md` and `docs/kernel/ch05-06-lemma-audit.md`. Keep the rule inventory separate from proving individual evaluator optimizations.
