---
title: "cache: replayed `tactic` module images can lose `Bind<Tac>` under demand re-elaboration"
status: open
labels: [cache,elaboration,classes,bug]
area: heather-in-heather
created: 2026-12-14
updated: 2026-12-14
---

When checking a module with `--cache` against a previously built `tactic` image
(especially after `--accept-stale-images` or `--build-jobs` in a multi-module
closure), elaborating a `Tac` binding statement fails with:

```
error[elab/unclassified]: `Tac<…>` has no `Bind` instance: this block is not over
a carrier, so `let … <- e;` has nothing to bind in (write `let x = e;` for a pure value)
```

## Minimal reproducer

With a populated cache where `tactic` was built by an earlier run / `build-jobs`:

```bash
heather check --no-daemon --limits memory=12G,cpu=600,core=0 --cache \
  -e 'fn f() → Tac<Nat> { let g <- goal(); pure(0) }' --import tactic
```

- Calling `goal().bind(λ g => pure(0))` directly **succeeds** on the same cache.
- Running the exact same `-e` twice against a fresh `--cache-dir` (where the
  first run builds `tactic` directly and the second run replays 21 semantic
  modules) **succeeds** on both runs.
- `Bind<Option>` (`let x <- Some(1); Some(x)`) succeeds even on the cache where
  `Bind<Tac>` fails.
- Observed downstream on `segtree_native.hthr`, `eytzinger_native.hthr`, and
  `linked_abi_demo.hthr` failing inside `lib/lang/ownership/owned.hthr:11236`
  (`let cg <- lookup(name);`) when `owned::owned` was demand-re-elaborated.

## Likely area

Difference between how `instance Bind<Tac>` (`lib/std/tactic/tactic.hthr:698`,
higher-kinded `Bind<M: Type → Type>` over a `W`-encoded recursive inductive
`Tac<A>`) is indexed/restored in `crates/cache` vs fresh module elaboration or
`--build-jobs` worker images.

## Done when

- `Bind<Tac>` resolves identically whether `tactic` is freshly elaborated,
  built by `--build-jobs`, or replayed from cache (including under
  `--only owned::owned`).
- Regression test in `crates/cli` or `crates/cache` covering `let g <- goal();`
  across fresh build, `--build-jobs`, and cache replay.
