---
title: Master red 2026-12-10 — heather-elab-unit fails to compile (unlinked heather_linked)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-10
updated: 2026-12-10
---

Nightly sentinel on master `89b9a757bb8e` (docs/issues: file CutSat BitVec, HGrind Phase 3, owned leaf inlining, and ABI cap issues).

Suite line (from `target/sentinel/report.md`): `== suite: no summary line ==` in 187 s (fresh box, exact images). Sentinel exit 1 (red); the report's failing-target list is empty because the suite stopped at a compile error before any Rust test target ran.

## Failing targets

- `heather-elab-unit` (lib test) — does not compile.

Last line of `target/sentinel/suite.log`:

```
error: could not compile `heather-elab-unit` (lib test) due to 7 previous errors; 16 warnings emitted
```

The compiler errors were not kept in `suite.log`; reproduced with
`cargo test -p heather-elab-unit --lib --no-run` (build only):

```
error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4637:19
     |
4637 |         let out = heather_linked::cutsat::solve_buffer(n_vars, words)?;
     |                   ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`

error[E0433]: cannot find module or crate `heather_linked` in this scope
    --> crates/elab-unit/../elab/src/host.rs:4655:29
     |
4655 |         let Some(verdict) = heather_linked::cc::solve_flat(words) else {
     |                             ^^^^^^^^^^^^^^ use of unresolved module or unlinked crate `heather_linked`
```

and five more of the same error at `host.rs:4658`, `4671`, `4674`, `4685`,
`4686` (`heather_linked::cc::CCProofEdge` / `CCVerdict::{Proved, Conflict, Sat, Overflow}`).

`crates/elab-lib/Cargo.toml:37` declares `heather-linked = { path = "../linked" }`;
`crates/elab-unit/Cargo.toml` (which compiles the same `crates/elab/src` sources)
has no `heather-linked` dependency.

## Bisect

The sentinel did not bisect: the report says "The last green run (6ccb4eecf4a3)
is not an ancestor of this commit; no bisect." (`git merge-base --is-ancestor
6ccb4ee origin/master` does report it as an ancestor in this checkout.)

From `git blame` / `git log -S heather-linked` instead:

- `host.rs:4637` and the `heather-linked` line in `crates/elab-lib/Cargo.toml`:
  `2885b63` cutsat, native, elab: reflected CutSat + certified native x86-64 solver (HGrind Phase 1)
- `host.rs:4655` (CC uses): `06bb12f` HGrind Phase 2: certified native x86-64 proof-producing CC + unified hgrind tactic

Both are direct first-parent commits on master (no merge, no PR number in the subject).

All seven errors are the same missing crate dependency in `heather-elab-unit`, so this looks like one cause.

The report also notes: relocation audit from 6ccb4eecf4a3 failed to run a library check (`target/sentinel/relocation-audit/check.log`: ``module `bool` is in two search directories … remove one copy or drop one `-L` ``), the same audit failure recorded in [[master-red-2026-12-06]].
