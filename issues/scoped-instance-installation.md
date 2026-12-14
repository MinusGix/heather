---
title: Scoped instance installation: use instance at module/block scope
status: closed
labels: [frontend,elaboration,traits,ergonomics]
area: language
created: 2026-08-07
updated: 2026-12-13
---

Decided wanted (user, 2026-08-07), regardless of how [[operation-indexed-classes]] resolves: a scoped form that installs a NAMED instance value as the resolution answer within a scope — `use instance nat_mul_monoid;` at module scope (this file works multiplicatively) and the `let instance` form at block scope (traits layer-2 slice §10 already notes the plain `let` HAS the behavior; this issue owns the keyword form and the module-level variant). Semantics already fixed by the record: scope beats registry, shadows the canonical table, never mutates it. The design questions are only: surface form; whether module-level installation is import-transitive (probably not — a file's context is its own); and the diagnostic when an installed value and a registry instance would disagree (none needed — shadowing is the point — but the trace should SHOW the installation as the winning scope entry).

Small; wants nothing; natural rider on whichever traits round next touches the resolver.

## Resolution (2026-12-13)

Implemented in Wave E Track #3 (alongside `hiding evidence`, per-class `hiding instances::<Class>` / `hiding instances::{C1, C2}`, and `explain-import` hidden-registry reporting):

- **Module scope (`use instance <path>;`):** contextual top-level `Item::UseInstance` validated against registered class dictionary conclusions, stored non-transitively per module in `Traits::used_instances`, journaled via `DeltaEvent::UseInstance` (persisted across module images and declaration records), indexed in `DemandIndex::use_instances` for order-independent elaboration, and consulted in `resolve.rs` Step 1.5 (most-recent-first, with child-to-parent upcast) ahead of the ambient registry while bypassing `DerivedInst` cache hits.
- **Block scope (`let instance …;`):** contextual block-level form (`let instance m = e;`, `let instance m: C<T> = e;`, `let instance _ = e;`, `let instance C<T> = e;`, `let instance expr;`, preserving ordinary `let instance = e;` / `let instance: T = e;` bindings), validated as a class dictionary in `statements.rs`, pushed onto `Cx::scoped_instances`, consulted first in `resolve.rs` Step 1 and `scope_upcast`, and bypassing per-declaration resolution memoization and `DerivedInst`.
- Documented in `docs/language/modules-design.md` §3.11 and verified in `crates/elab/tests/scoped_registries.rs` and `crates/cli/src/explain_import.rs`.
