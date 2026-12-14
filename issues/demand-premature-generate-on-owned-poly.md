---
title: "demand: `check_generators` fires later `Item::Generate` prematurely during polymorphic `owned fn` elaboration"
status: open
labels: [elaboration,demand,ownership,bug]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

In a module that defines both a polymorphic `owned fn` template and concrete
`owned fn` instantiations followed by `generate prove_spec_total("<fn>", <fn>::program);`
(e.g. `lib/native/data/poly_data_native.hthr`), cold elaboration fails with:

```
error[elab/unclassified]: `poly_segtree_sum_set::program` is qualified by
`poly_segtree_sum_set`, which is neither an imported module nor a type or
function in scope here with a member by that name
```

even though `poly_segtree_sum_set::program` **is** emitted and resolves cleanly
in any `theorem` (and even in `generate prove_spec_total(...)` on an incremental
replay where the polymorphic template was already cached).

## Root cause

1. While elaborating a polymorphic `owned fn` template (or an item before the
   concrete instantiations), a name lookup misses in `self.names` and calls
   `DemandCtx::check_generators` (`crates/elab/src/demand.rs:402`).
2. `check_generators` eagerly demands **every** `Item::Generate` in the module,
   including `generate prove_spec_total(...)` at the bottom of the file, while
   the polymorphic `owned fn` is still active on the demand stack.
3. Inside `prove_spec_total`, evaluating `poly_segtree_sum_set::program` demands
   `poly_segtree_sum_set`, whose body calls the polymorphic `owned fn` — which
   is already active, forming a demand cycle. `demand` declines to re-enter it,
   so `poly_segtree_sum_set::program` is never synthesized before
   `prove_spec_total` evaluates its arguments.

## Workaround

`lib/native/data/poly_data_native.hthr` currently writes the 5-line
`theorem <fn>_pres_total()` directly (same as `linked_abi_demo.hthr`), which is
not an `Item::Generate` and therefore is never fired prematurely.

## Fix ideas

- Do not fire `Item::Generate` items positioned *after* the currently active
  item in the same module during intra-module `check_generators`, or restrict
  `check_generators` so speculative probes inside `owned` / class-method
  dispatch never trigger unrelated `Item::Generate` hooks.
- Add a regression test with a polymorphic `owned fn` + concrete wrapper +
  `generate prove_spec_total(...)` checked cold (`--no-cache`).

## Related

- `crates/elab/src/demand.rs` (`check_generators`, `check_prefixed_name`)
- `lib/native/data/poly_data_native.hthr`
