---
title: owned fn: one-declaration crates/linked export to link verified owned fns into heather
status: open
labels: [ownership,native,linking,self-hosting]
area: heather-in-heather
milestone: [nh-ownership,nh-library]
created: 2026-12-04
updated: 2026-12-04
---

`heather compile-owned --asm foo.s` already emits linkable System V assembly
with a clean C ABI and a zero-axiom certificate (`docs/native/owned-native-cli.md`),
while `crates/linked` (`scripts/linked`) currently only wires `runtime fn`
exports (`sha256`, `scanner`).

## What is wanted

Extend the `crates/linked` export & regeneration pipeline so a certified
`owned fn` (such as a verified flat-array union-find / congruence-closure core
for `crates/elab/src/blackboard.rs`, or a native `owned fn` lexer) can be
exported, kernel-certified, checked by CI against drift, and called directly
from Rust with one manifest/declaration entry — letting `heather` dogfood
verified `owned fn` code cleanly without bootstrap circularity.

## Related
- [[owned-ergonomics-and-magick]]
- [[compile-owned-end-to-end-certificate]]
- [[linked-assembly-bootstrap]]
- [[self-lexer-linked]]
