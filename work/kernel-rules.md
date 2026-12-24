---
title: Check the rules that the small core doesn’t have
reviewed: 2026-12-23
---
## Done when
For a proof about an infinite stream or a family of mutually defined types, you can find the exact rules Heather used, see which have been proved sound and try a near miss the kernel must reject.

## Evidence
The rules of today's kernel are in one short specification, `docs/kernel/k1-spec.md`, and `lean/k1` proves models for most of them. Infinite data is a declaration with fields instead of the earlier `M`. Quoted code is no longer in the kernel. A review of both kernels is in progress in another session.

## Remaining
Start with taking the first item from a stream. Follow the rule through type checking and evaluation, including what happens under a binder. Record where we have a proof and where we have only tests.

## Resume
Read the review's branch first. Then take `CoIndDecl` in the specification: match its formation, its fields and `Corec` to the code in `crates/k1` and `crates/k1-arena`, and to `lean/k1`. Exercise the same term in two contexts, both shared and unshared.

## Handoff
See [[kernel-soundness-review]] and [[metatheory-lemma-sweep]]. `docs/kernel/type-theory-ledger.md` and `docs/kernel/delam-extensions.md` describe the previous kernel. `crates/k1-corpus/tests/damage.rs` breaks proofs on purpose. Keep the list of rules separate from proving single shortcuts.
