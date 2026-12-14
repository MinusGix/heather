---
title: "cache: replayed `tactic` module images can lose `Bind<Tac>` under demand re-elaboration"
status: closed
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

## Log

### 2026-12-14 — Root cause and fix

Reproduced immediately after merging `master` (`2517e0751`), both on warm
demand-first `DeclRecordCache` replay (`heather check --cache -e 'fn f() → Tac<Nat> { let g <- goal(); pure(0) }' --import tactic`
on run 2 against a fresh `--cache-dir`) and even with no cache at all on a
single file where a tier-2 W-encoded `Bind` carrier (`FwdTac<A>`) is demanded
before its field types (`FwdReq`, `FwdResp`).

**Root cause:**
1. When a client demands `Tac` before `Req`/`Resp` are materialized in Ψ,
   `IncrementalDeclProvider::lookup` misses `Tac`'s cached `DeclRecord` because
   `Tac#canon` depends on `Req#tycode` and `Resp`, so `Tac` falls back to
   elaborating from source (`InductivesMut::elab_inductive_lineage` in
   `crates/elab/src/inductive.rs`).
2. `elab_inductive_lineage` suspended demand (`let saved_demand = self.pass.demand.take()`)
   around post-commit `register_w_canon` / `register_m_sig` / `register_gen_defs`
   (originally added in `fcd8f34e3f4` for `bounded_list.hthr` alongside the real
   fix: checking `shadowed_locally` before `global_value` and pausing demand on
   the speculative closure-member rival probe).
3. With demand suspended and `Req`/`Resp` not yet materialized,
   `register_w_canon` silently failed and committed `Tac` **without**
   `GenDef::WCanon(Tac.tag)` (`Tac#canon`). (The same also silently dropped
   `D#tycode_fn` / `D#proj` on parameterized records/inductives referencing
   unmaterialized field types, causing cascading `DeclRecord` misses.)
4. Without `Tac#canon`, every `Tac<…>` lowering emitted inline `ElimW`, which
   `Holes::tm` in `crates/elab/src/gendefs.rs` does not match inside
   `constructor_spelling`, so higher-kinded unification `?M(?A) ≟ Tac<GoalInfo>`
   failed to infer `M := Tac` and `Bindings::restate_bind_error` reported
   `` `Tac<…>` has no `Bind` instance ``.

**Fix:**
- `crates/elab/src/inductive.rs` (`elab_inductive_lineage`): keep `self.pass.demand`
  active during `register_w_canon` / `register_m_sig` / `register_gen_defs`, and
  abort immediately when `demand.has_pending()` so the demand driver rolls back
  to its pre-inductive checkpoint, materializes the field dependencies, and
  retries `ind` (hitting `DeclRecordCache` on warm replay or registering
  `D#canon` / `D#tycode_fn` cleanly on cold elaboration).
- `crates/elab/src/gendefs.rs` (`register_gen_defs`): bail early between
  best-effort registration steps as soon as a pending demand is recorded.
- Regression tests:
  - `crates/elab/tests/order_independence.rs` (`tier2_bind_carrier_demands_field_deps_for_w_canon`)
  - `crates/cli/tests/unified_demand_cache.rs` (`tier2_bind_carrier_and_param_record_replay_cleanly_from_cache`,
    covering fresh build, warm demand-first replay, new-client replay with zero
    cascading misses, and `--build-jobs 2` + replay, for both tier-2 `Bind`
    carriers and parameterized records).
- Verified `lib/std/data/bounded_list.hthr`, `lib/std/tactic/tactic.hthr`
  (fresh, `--build-jobs 2`, and warm `-e` replay), and `--only owned::owned`
  on `lib/lang/ownership/owned.hthr` (cold + warm replay).
