---
title: A generated instance is not demanded on its first use under --cache
status: closed
labels: [elaboration,caching,instances]
area: infrastructure
created: 2026-12-18
updated: 2026-12-18
---

Under `--cache`, the first comparison at a type whose equality test comes
from `generate decidable_eq(T)` in an imported module was refused. The
same file was accepted without `--cache`, and a second comparison in the
same file was accepted.

```heather
// leaf.hthr
import bool;
import derive;

inductive Vendor { Intel, Amd }

generate decidable_eq(Vendor);
```

```heather
// client.hthr
import bool;
import leaf;

fn same(a: Vendor, b: Vendor) → Bool { a == b }
```

```
error[elab/unclassified]: this is a proposition, but a `Bool` is expected here, and it has no `Decide` instance to read its decision as one
```

(`heather check --cache`, `leaf.hthr` then `client.hthr` with a fresh
cache directory, 2026-12-18.) It was met in the x86 model copy
([[rattle-x86-model-adoption]]): `c.vendor == q.vendor()` in
`lib/x86/config/quirk.hthr`, where `Vendor` and its `generate` sit in
`lib/x86/config/config.hthr`.

## Cause

Demand elaborates an import's items when something asks for them. A
written `instance` has a row in the instance index, so an instance miss
finds it by class and head (`DemandContext::check_instances`). The
instances a `generate` writes are not known until the generator runs, so
they have no row. `generate` items were demanded after a *name* miss only
(`DemandContext::check_generators`), and `a == b` names nothing the
generator declares. The second comparison passed because by then some
other miss had run the generator.

## Fix

After an instance miss, `DemandContext::check_instance_generators`
buffers every unvisited `generate` item of the active module and of the
modules in its closure, the same buffer a name miss fills. The buffer is
discarded when the item succeeds and becomes a demand when it fails, so a
goal that needed no generator pays nothing. `Elaborator::resolve` calls
it beside the existing instance demand.

Tests: `first_use_of_an_imported_generated_instance_is_demanded` in
`crates/cli/tests/unified_demand_cache.rs` (refused before the fix; also
holds that a type with no decision is still refused), and the instance
section of `check_generators_buffers_until_item_fails` in
`crates/elab/src/demand.rs`.

## Left open

A `generate` that writes instances could declare which classes and heads
it will write, giving it rows in the instance index and making the demand
exact. As written, a failing item that missed an instance runs every
unvisited generator in its closure before it is refused.
