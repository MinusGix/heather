---
title: owned fn: one-declaration crates/linked export to link verified owned fns into heather
status: closed
labels: [ownership,native,linking,self-hosting]
area: heather-in-heather
milestone: [nh-ownership,nh-library]
created: 2026-12-04
updated: 2026-12-06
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
- [[owned-linked-closed-form-precondition]]

## Log

- 2026-12-04: Done. An `owned fn` export is one row of `crates/linked/generated/OWNED.tsv`
  (`<module>\t<function>`, or `<symbol> = <function>`); no parameter list is
  written, the `.s` states it.

  - `heather compile-owned --asm` now states the symbol's signature and a
    machine-read `# stack:` line (bytes the call takes, the floor, whether any
    call is guarded), and names its certificate by file name, so the text is
    the same wherever it is written.
  - `scripts/linked` compiles each row with `compile-owned --symbol … --asm`
    (certificate checked: zero-axiom `EndToEnd`), memoised on the binary and
    the closure of the module and of everything `compile-owned` loads
    (`heather linked-exports --owned-rows`).
  - `heather_cli::linked::owned_rs` writes `generated/owned.rs`: the
    `global_asm!`, the code declared over pointers and counts, and a safe
    wrapper over `&[uN]` / `&mut [uN]` / `uN` (a pair for two answers), its
    `SAFETY` comment `EndToEnd`'s premises. Records, `move`d sequences, view
    answers, more than two answer words, and programs with a guarded call
    (which would exit the caller) are refused by name.
  - Drift: `crates/cli/tests/native_linked.rs` recompiles every owned row and
    compares; `linked_exports.rs` holds `owned.rs` to its generator.
  - First client: `uf_find` and `uf_union` of
    `lib/_tests/lang/ownership/owned_union_find_tests.hthr`, wrapped as
    `heather_linked::union_find::UnionFind`; `crates/linked/tests/union_find.rs`
    holds the linked code to the source transcribed into Rust on arbitrary
    arrays, the module's evaluated theorems, and an independent partition.
  - Found on the way: the `compile-x86` daemon fast path forwarded `--limits`
    to a running daemon, which refused it, failing every `scripts/linked`
    compile; such runs now stay local, as `check`'s do.

  The wrappers' precondition (`spec_pres`) is now proved in closed form per
  export ([[owned-linked-closed-form-precondition]], closed). Not yet linked: a
  blackboard congruence-closure core or a native owned lexer (the next
  clients this enables).
- 2026-12-06: The native data-structure bench (`scripts/bench-native --data-structures`) measures `uf_find`/`uf_union` against Rust over chain, balanced and mixed workloads; `sort_u64` is registered there but not linked yet: [[owned-sort-u64-linking-cost]].
