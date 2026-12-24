---
title: Demand misses Decide<Le> for a transparent Nat::Lt goal
status: closed
labels: [elaboration,caching,instances]
area: infrastructure
created: 2026-12-16
updated: 2026-12-24
---

While reducing [[swiss-table-demand-fallback]], a comparison exposed a
separate failure. Eager elaboration finds the decision procedure for
`0 < n`. Demand reports no instance for `Decide<<(0, n)>` and the CLI
silently retries the full closure on every warm check.

In an isolated directory copy `lib/std/core/{logic,bool}.hthr` and
`lib/std/num/nat.hthr`. Prepend `import peer;` to the copy of
`bool.hthr` and put `import bool;` in `peer.hthr` to force cyclic
demand replay. Use these two files.

```heather
// probe.hthr
import logic;
import bool;
import nat;
fn test(n: Nat) -> Nat { if 0 < n { 1 } else { 0 } }
```

```heather
// main.hthr
import probe;
fn result(n: Nat) -> Nat { test(n) }
```

Run `heather check --no-daemon --cache-dir cache -L . --timings run.tsv main.hthr`
three times. The second and third runs repeat the prelude and replay
six modules. With `1 <= n` in place of `0 < n` and a fresh cache,
the third run replays a single exact demand bundle.

In `lib/std/num/nat.hthr`, `Nat::Lt(n, m)` unfolds to
`Nat::Le(n + 1, m)`. The library defines an instance for the latter.
Inspect `demand_instances_for_goal` in `crates/elab/src/resolve.rs`,
where the preferred head `Lt` narrows the candidates. Demand should
find instances through transparent heads without pulling in unrelated
instances. Cover both spellings, a missing instance and shadowing.

## Log

- 2026-12-24: Closed: done. Tried: if 0 < n finds its decision, evaluates, and the second run is a hit. fn f(n: Nat) -> Nat { if 0 < n { 1 } else { 0 } } with f(3) = 1 by Refl() checks with std::core and std::num; crates/k1-modules/src/lazy.rs loads instances by need
