---
title: Retire legacy grind.hthr (~3.4k LOC) by closing final parity gaps in hgrind
status: open
labels: [tactics,grind,egraph,cleanup,heather-in-heather]
area: tactics
milestone: [tac-general]
created: 2026-12-11
updated: 2026-12-11
---

After retiring `blackboard.hthr`, 8 legacy `solver_*.hthr` modules, and Rust `crates/elab/src/blackboard.rs` (~8.5k LOC total), `lib/std/tactic/tactics.hthr` still exports **both** legacy `grind` (`lib/std/tactic/grind.hthr`, 3,375 LOC) and `hgrind` (`lib/std/tactic/hgrind*.hthr`).

Only **4 non-test library files** still import `grind` directly:
- `lib/native/native_structured_meaning.hthr`
- `lib/std/os/linux/linux_world_co.hthr`
- `lib/std/parser/parser_diagnostics.hthr`
- `lib/std/num/float/round_real.hthr`

Plus ~13 `lib/_tests/std/tactic/grind*_tests.hthr` / `list_index_tests.hthr` / `counterexample_tests.hthr` / `tactic_import*_tests.hthr` files and `crates/elab/tests/support/parser.rs`.

## Remaining Parity Gaps to Close in `hgrind`

1. **Public aliases & API parity (`lib/std/tactic/hgrind.hthr` / `tactics.hthr`):**
   - Provide `grind`, `grind_with`, `grind_using`, `grind_by`, and `grind_report` backed by `hgrind`.
2. **Used-hint reporting (`grind_report`):**
   - Track which offered hints / registered lemmas actually participated in the emitted proof term and emit the minimal used-subset report via `Say` (core design goal from [[grind-port]]).
3. **`RingEq` dispatch:**
   - Support ring-equality goals/subgoals via `Req::RingEq` (covering `lib/_tests/std/tactic/grind_ring_tests.hthr`).
4. **Lazy `CoTree::obs` WHNF:**
   - Support codata observation stepping (`grind_codata_tests.hthr` and `lib/std/os/linux/linux_world_co.hthr`).
5. **`Defeq`-modulo near-E-matching:**
   - Support near-E-matching where a pattern head/argument matches modulo definitional equality (`grind_premise_tests.hthr`, `parser_diagnostics.hthr::commit_chain`).
6. **`crates/elab/tests/support/parser.rs` prefix check:**
   - Measure `semantic_parser_warmup` after switching `parser_diagnostics.hthr` onto `hgrind` (or factor a lightweight `hgrind_cc` entry point without `bitvec` if debug-mode warmup cost matters).

## Related

- [[grind-port]]
- [[hgrind-phase3-ematching-and-case-splits]]
- [[hgrind-proof-power-conjunctions-and-splits]]

## Done when

- `hgrind` closes all 4 remaining non-test files and all legacy `grind_*_tests.hthr` suites with `--deny-axioms`.
- `tactics.hthr` exports a single unified `grind` (`hgrind` as alias or primary).
- `lib/std/tactic/grind.hthr` (~3,375 LOC) is deleted and `./scripts/lib-closures` + `./scripts/test -p heather-elab` pass cleanly.
