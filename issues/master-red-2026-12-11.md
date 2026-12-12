---
title: Master red 2026-12-11 — heather-elab-unit does not compile (unresolved heather_linked)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-11
updated: 2026-12-11
---

Nightly sentinel on master `6198ffe0e08d` (Merge pull request #971).

Suite line: `== suite: no summary line ==` in 97 s (fresh box, exact images).

The suite never ran: the build of one test target failed, so `scripts/test`
printed no summary line. `scripts/sentinel run` exited 1.

## Failing targets

`target/sentinel/report.md` lists none ("Red. Failing targets:" followed by an
empty list), because no target reached a `[done … FAIL` line. The one failure
in `target/sentinel/suite.log` is its last line:

```
error: could not compile `heather-elab-unit` (lib test) due to 7 previous errors; 16 warnings emitted
```

- `heather-elab-unit` (lib test) — build failure

`suite.log` keeps only that closing line, not the seven errors. Rebuilding the
target alone at the same commit (`cargo test -p heather-elab-unit --lib --no-run`,
nothing run) prints them; all seven are the same `E0433` in
`crates/elab/src/host.rs`, at lines 4637, 4655, 4658, 4671, 4674, 4685, 4686:

```
error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4637:19
     |
4637 |         let out = heather_linked::cutsat::solve_buffer(n_vars, words)?;
     |                   ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`
     |
     = help: if you wanted to use a crate named `heather_linked`, use `cargo add heather_linked` to add it to your `Cargo.toml`

error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4655:29
     |
4655 |         let Some(verdict) = heather_linked::cc::solve_flat(words) else {
     |                             ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`
     |
     = help: if you wanted to use a crate named `heather_linked`, use `cargo add heather_linked` to add it to your `Cargo.toml`

error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4658:41
     |
4658 |         let flatten_edges = |edges: Vec<heather_linked::cc::CCProofEdge>| -> Vec<u64> {
     |                                         ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`

error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4671:13
     |
4671 |             heather_linked::cc::CCVerdict::Proved { edges } => {
     |             ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`
...
error: could not compile `heather-elab-unit` (lib test) due to 7 previous errors; 16 warnings emitted
```

`crates/elab-unit/Cargo.toml` at this commit has no `heather-linked`
dependency; `crates/elab-lib/Cargo.toml:37` has
`heather-linked = { path = "../linked" }`. Both packages compile
`crates/elab/src/lib.rs`.

## Bisect

The sentinel ran no bisect. The report says:

> The last green run (6ccb4eecf4a3) is not an ancestor of this commit; no bisect.

`git merge-base --is-ancestor 6ccb4eecf4a3 6198ffe0e08d` exits 0 here, so it
is an ancestor; `scripts/sentinel` prints that sentence whenever the bisect
condition `ancestor and failing` is false, and here `failing` was empty
(scripts/sentinel:417–423).

In place of a bisect, from `git log -S` over `crates/elab/src/host.rs` (not
from rebuilding each commit):

- `heather_linked::cutsat::solve_buffer` first appears in `2885b63`
  "cutsat, native, elab: reflected CutSat + certified native x86-64 solver
  (HGrind Phase 1)" (2026-12-09). That commit adds `heather-linked` to
  `crates/elab-lib/Cargo.toml` and does not touch `crates/elab-unit/Cargo.toml`.
- `heather_linked::cc::solve_flat` first appears in `06bb12f` "HGrind Phase 2:
  certified native x86-64 proof-producing CC + unified hgrind tactic"
  (2026-12-09), which touches no `Cargo.toml`.

Both are commits directly on master's first-parent line, with no PR number in
their subjects. 47 first-parent commits separate the last green run
(`6ccb4eecf4a3`, 2026-12-07) from this head.

## Relocation audit

The report also notes:

> Relocation audit from 6ccb4eecf4a3: a library check failed (`target/sentinel/relocation-audit/check.log`).

`check.log` is one line, the same one [[master-red-2026-12-06]] recorded:

```
error: module `bool` is in two search directories (`lib/std/core/bool.hthr`, `/home/user/heather/target/sentinel/relocation-audit/old/lib/std/core/bool.hthr`) — that is an error, not a precedence: remove one copy or drop one `-L`
```

## Assessment

One cause for the red suite: all seven errors are the same unresolved
`heather_linked` path in one file of one target. The relocation audit's
failure is a separate message in a separate log. Because the build stopped
the suite, nothing here says whether any test would fail once it compiles.

## Log
