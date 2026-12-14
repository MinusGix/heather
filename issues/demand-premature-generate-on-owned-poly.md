---
title: "demand: `check_generators` fires later `Item::Generate` prematurely during polymorphic `owned fn` elaboration"
status: closed
labels: [elaboration,demand,ownership,bug]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

In a module that defines both a polymorphic `owned fn` template and concrete
`owned fn` instantiations followed by `generate prove_spec_total("<fn>", <fn>::program);`
(e.g. `lib/native/data/poly_data_native.hthr`), cold elaboration failed with:

```
error[elab/unclassified]: `poly_segtree_sum_set::program` is qualified by
`poly_segtree_sum_set`, which is neither an imported module nor a type or
function in scope here with a member by that name
```

even though `poly_segtree_sum_set::program` **is** emitted and resolves cleanly
in any `theorem` (and even in `generate prove_spec_total(...)` on an incremental
replay where the earlier items were already cached).

## Root cause

Three interacting demand bugs caused this failure:

1. **Catch-all `check_generators` polluted `DemandContext::pending` on
   speculative/recoverable `name_miss` calls.**
   In `lib/native/data/poly_data_native.hthr`, the earlier theorems
   `u64_min_assoc`, `u64_min_unit_l`, and `u64_min_unit_r` contain `if`
   expressions whose condition is a local `Bool` variable (`b1`, `b2`, `x`,
   `b`), e.g. `if b1 { a } else { b }` and
   `if x { (0xFFFFFFFFFFFFFFFF: u64) } else { a }`.
   The parser lowers `if c { yes } else { no }` to `decide_bit<c>()`
   (`crates/syntax/src/parser.rs:8857`), and `Inference::elab_condition`
   (`crates/elab/src/inference.rs:470`) tries the proposition reading first
   before falling back to the `Bool` reading. Elaborating the type argument `c`
   (`b1`, `b2`, `x`, `b`) via `elab_ty` fails at `inductive.rs:2397` with
   `self.name_miss("b1", "unknown type `b1`", span)` (and similarly for
   `"b2"`, `"x"`, `"b"`). Because `name_miss` saw `NameRes::NotFound` (a local
   variable is not in `self.names`), it called `DemandContext::check_generators`,
   which eagerly wrote every `Item::Generate` in the module into
   `DemandContext::pending`. Even though `elab_condition` immediately recovered
   via the `Bool` fallback and the theorem returned `Ok(())`, the demand driver
   still saw `pending = Some(...)`, rolled back the succeeding theorem, and
   ran `generate prove_spec_total("poly_segtree_sum_set", poly_segtree_sum_set::program)`
   before `poly_segtree_sum_set` had been visited. (The same premature firing
   also occurred for `Projections::type_subject` probing `elab_infer` on
   builtin `Nat` in `Nat.dval`.)
2. **`NameRes::NoSuchQualifier` skipped `check_prefixed_name`.**
   When `generate prove_spec_total(...)` ran before `poly_segtree_sum_set` was
   elaborated, looking up `poly_segtree_sum_set::program` returned
   `NameRes::NoSuchQualifier("poly_segtree_sum_set")` from `self.names`.
   `NameLookup::resolve_name_kinds` (`crates/elab/src/name_lookup.rs`) only
   invoked `check_prefixed_name` on `NameRes::NotFound`, letting
   `NoSuchQualifier` fall through to `other => other` without demanding
   `owned fn poly_segtree_sum_set` — producing the exact diagnostic above (and
   also breaking legitimate forward references to `f::companion` of a later
   `Item::Prefixed`).
3. **`DemandContext::lookup_in_index_kinds` short-circuited qualified lookups
   on `NeedsGenerators`.**
   When a module contained any `Item::Generate`, `resolve_bare_in_mode_kinds`
   returned `LookupOutcome::NeedsGenerators([in_mod])` rather than `NotFound`,
   causing `lookup_in_index_kinds` to return early and skip module-qualified,
   inductive-constructor (`T::Ctor`), and closure-member splits for `::` names.

## Fix

- **`crates/elab/src/demand.rs`, `crates/elab/src/module_pass.rs`,
  `crates/elab/src/parallel_theorems.rs`**:
  Buffer catch-all `Item::Generate` candidates recorded by `check_generators`
  in a dedicated `pending_generators: RefCell<Vec<ItemId>>` separate from
  targeted `pending: RefCell<Option<DemandNeed>>`. `has_pending()` remains
  targeted-only (so recoverable fallbacks never abort early), and the demand
  drivers call `take_pending_after(r.is_err())` so buffered generators are
  discarded whenever the item succeeds (`Ok`) and promoted to a demand only
  when the item actually fails (`Err`) with no targeted demand. Also allow
  `lookup_in_index_kinds` to continue into `::` splits when `bare` is
  `LookupOutcome::NeedsGenerators(_)`, falling back to `bare` only if no
  qualified static/prefixed hit is found.
- **`crates/elab/src/name_lookup.rs`, `crates/elab/src/lib.rs`**:
  Call `check_prefixed_name` on `NameRes::NoSuchQualifier(_)` (so forward
  references to `f::companion` of an unvisited `Item::Prefixed` /
  `Item::PrefixedRecord` demand `f`), and allow `name_miss` to buffer
  `check_generators` on `NameRes::NoSuchQualifier(_)` as well.
- **Tests**:
  - Unit tests in `crates/elab/src/demand.rs`
    (`check_generators_buffers_until_item_fails`,
    `lookup_in_index_finds_qualified_inductive_and_prefix_despite_generators`).
  - Integration tests in `crates/elab/tests/tactic_generate.rs`
    (`speculative_if_bool_and_type_subject_do_not_prematurely_fire_generate`,
    `forward_reference_to_prefixed_companion_and_later_generate`).

## Related

- `crates/elab/src/demand.rs` (`check_generators`, `take_pending_after`, `lookup_in_index_kinds`)
- `crates/elab/src/name_lookup.rs` (`resolve_name_kinds`)
- `crates/elab/src/module_pass.rs` (`elab_item_demand`, `elab_item_demand_multi`, `check_item_demand`)
- `crates/elab/src/parallel_theorems.rs`
- `lib/native/data/poly_data_native.hthr`
