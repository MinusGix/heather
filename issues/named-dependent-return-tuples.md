---
title: Surface: named dependent return tuples (and replacing nested `Mutated`)
status: closed
labels: [surface,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-28
updated: 2026-12-01
---

Two surface features want the same return-position form:

1. **Multi-value returns with dependent returned views** (`docs/language/ownership-design.md` §2, archive §27.2):
   ```heather
   fn field(line: List<u8>, k: u64) → (lo: u64, hi: u64, f: &{line[lo .. hi]} List<u8>)
   ```
   Here `f`'s returned-view region mentions earlier return components (`lo`, `hi`), and callers destructure the returned tuple (`let (lo, hi, f) = field(line, k);`).

2. **Cleaner pure meaning for `&mut` functions** (replacing nested `Mutated<A, Mutated<B, R>>`):
   Today `fn swap_sum(a: &mut Nat, b: &mut Nat) → Nat` elaborates to `Mutated<Nat, Mutated<Nat, Nat>>`, which is noisy in proofs (`.value.after`, `Mutated(x, Mutated(y, r))`). Once named return tuples exist, a function with `&mut` parameters can naturally return a flat named tuple of its result and updated parameters (collapsing a single updated `&mut` parameter with no return value directly to its type, e.g. `sort(xs: &mut List<u64>)` having pure meaning `List<u64> → List<u64>`).

## Scope

1. **Grammar:** `→ (x1: T1, x2: T2, …)` (with optional `&{…}` returned-view annotations on components, and later bindings able to reference earlier component names).
2. **Lowering:** Desugar to a generated anonymous/per-declaration `record` (or nested dependent Σ with named projections) so kernel proofs access `.lo`, `.hi`, `.f` cleanly without a new kernel former.
3. **Destructuring:** `let (a, b, c) = e;` and `let (lo, hi, f) = field(line, k);` in blocks.
4. **Unify `&mut` returns:** Migrate `Mutated<A, Mutated<B, R>>` onto the flat named-tuple return convention once `loops.rs`, `measure.rs`, and `path_calls.rs` are updated together.

## Log

- 2026-12-01: Landed. Grammar: `→ (x1: T1, …)` and `→ (T1, T2)` in `fn` results
  (`TyKind::Tuple`, `Parser::at_return_tuple`), `&{…}`/`&` views per component,
  the tuple expression `(e1, e2)` (sugar for `⟨e1, e2⟩`), and `let (a, b) = e;`
  (positional `LetRecord`, also over a call that lends places `&mut`).
  Lowering: `crates/elab/src/return_tuples.rs` turns each tuple into a record
  `f#ret` declared beside `f`, applied to the type and value parameters its
  components mention (renaming a parameter where a component shares its name),
  before any entry point elaborates the module. Several `&mut` parameters now
  return one flat tuple `(a, b, value)`; call sites read the places from the
  end (`\0end:k`, `Inductive::field_index`), and statements/measure/path-call
  checks and the `owned` reflector accept it. Tests:
  `lib/_tests/lang/return_tuples_tests.hthr`, `crates/syntax/tests/return_tuples.rs`,
  `crates/syntax/tests/fmt.rs`, tree-sitter fixture `return-tuples.hthr`.
  Left over: [[return-tuple-follow-ups]]. Found on the way:
  [[returning-loop-duplicate-access-image]] (pre-existing).
