---
title: "owned: deeper template-level reflection checking for polymorphic `owned fn`s"
status: closed
labels: [ownership,diagnostics,polymorphism,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

Today, a polymorphic `owned fn` template gets two early checks at its definition
site:

1. `crates/elab/src/lifetimes.rs` checks surface borrowing, mutability, and
   aliasing rules.
2. `template_check_poly` in `lib/lang/ownership/owned.hthr` rejects concrete
   (non-dependent) closure parameters early.

However, most reflection-level restrictions — unsupported expression forms,
calls to non-reflectable recursive stdlib functions, unreflectable pattern
matches, or unsupported loop shapes — are **not** checked until a downstream
concrete `owned fn` instantiates the template. That produces confusing
instantiation-site errors that point at the 2-line wrapper instead of the
generic body (and lets broken library templates check green if untested).

## Wanted

A lightweight structural template validator run inside `owned` on polymorphic
`owned fn`s (without requiring concrete `WordRepr` / `TypeDesc` layouts):

- Walk the template body (and its lifted loops) with abstract placeholders for
  type parameters `T` and constraint dictionaries.
- Reject constructs that can *never* reflect for any concrete instantiation:
  - higher-order closures / returning functions,
  - unsupported match/inductive constructs on concrete non-packed types,
  - calls to concrete non-`owned`, non-builtin recursive functions,
  - unreflectable `while` / `for` shapes.
- Keep diagnostics pointing at the template's own declaration/expression while
  staying conservative (never falsely rejecting valid typeclass calls `T.op(...)`
  or `List<T>` operations).

## Related

- `lib/lang/ownership/owned.hthr` (`template_check_poly`, `is_poly_global`)
- `crates/elab/src/lifetimes.rs`
- `lib/_tests/lang/ownership/owned_poly_tests.hthr` (`bad_poly_closure`)

## Resolution

Implemented a lightweight structural template validator inside `template_check_poly`
in `lib/lang/ownership/owned.hthr` that runs at definition time on every polymorphic
`owned fn` without requiring concrete `WordRepr`/`TypeDesc` layouts:

- **Signature & closure validation** (`template_check_sig_go`, `tcheck_expr`):
  rejects concrete non-dependent function parameters, function return types
  (including after peeling `Mutated` / multi-`&mut` return tuples), `let`-bound
  concrete function values, non-erased lambda values in runtime positions, and
  higher-order local applications — while allowing type parameters, static
  function parameters mentioning type parameters (`op: T → T → T`), typeclass
  dictionaries/projections, and erased proofs (including `∀`/implication proofs
  and squashes).
- **Concrete recursive non-`owned` callees** (`tcheck_check_callee`,
  `tcheck_body_is_rec`): rejects calls to concrete non-`owned`, non-builtin
  recursive functions (both `decreases`-recursive `::body` functions and
  structurally recursive `Nat`/`List`/`W`-recursor functions), while conservatively
  allowing builtins, polymorphic globals (including polymorphic `owned fn`s and
  typeclass helpers), `WordRepr`/`PackedRepr` namespaces, concrete `owned fn`s,
  and non-recursive inlineable helpers/projections.
- **Unsupported inductive pattern matches** (`tcheck_check_match`,
  `tcheck_check_scrut_ty`): rejects direct matches on `Nat`, `List`, and arbitrary
  concrete/non-niche multi-constructor payload inductives while allowing `Bool`,
  `Decidable`, `Option<...>`, flat enums, single-constructor records, registered
  `WordRepr`/`PackedRepr` types, and polymorphic niche-shaped `(0-field, 1-field)`
  inductives.
- **Loop shapes & lifted helpers** (`tcheck_open_and_walk_decl`,
  `tcheck_fold_call`, `tcheck_check_state_ty`): recursively opens and validates
  lifted `while` loops (`f#run`), `for` step helpers (`f#step`, including
  returning `for_in` loops and packed word-record lists), and `Loop::steps`
  loops, rejecting raw inline `foldl` lambdas, `for`/`foldl` over non-`List`
  types, and closure loop state.

Added 10 positive controls (including returning `for` loops and `for` over
packed word-record lists) and 16 new template-level `expect-error` negative
tests (18 total expected refusals) in
`lib/_tests/lang/ownership/owned_poly_tests.hthr` and verified zero-axiom across
all polymorphic test suites and native modules.
