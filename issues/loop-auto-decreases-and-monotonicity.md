---
title: Loops: auto-infer common decreases measures and auto-publish inner-loop monotonicity/bounds
status: closed
labels: [language,loops,tactics,ergonomics]
area: language
milestone: [lang-sequencing,nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Writing natural scanner/parser/cursor loops in Heather currently hits two
termination walls:

1. **Manual `decreases` boilerplate:** Every `while i < n { ... i := i + 1; }`
   or `while 0 < left { left := left - 1; ... }` requires writing
   `decreases (n - i).toNat()` or `decreases left.toNat()` by hand.
2. **Opaque inner loops break outer termination:** In a natural lexer:
   ```heather
   while i < n decreases (n - i).toNat() {
       if is_space(b) { i := i + 1; }
       else if is_alpha(b) {
           i := i + 1;
           while i < n decreases (n - i).toNat() {
               if !is_ident_cont(c) { break; }
               i := i + 1;
           }
       }
   }
   ```
   the outer `while` fails because the lifted inner `while` returns an opaque
   `i__1` — `bv_omega` knows neither `i < i__1` nor `i__1 <= n`, forcing users
   into fake fuel counters (`let mut left: u64 = n; while 0 < left { left := left - 1; ... }`,
   as seen throughout `examples/owned-native/filters.hthr`).

## What is wanted

1. **Auto-inferred `decreases`:** When a `while` loop omits `decreases`, infer
   standard measures from the loop guard and step updates:
   - `while i < n` / `while i < xs.len()` with `i` strictly increasing → `(n - i).toNat()`
   - `while 0 < k` / `while lo < hi` with `k` decreasing or `hi - lo` shrinking → `k.toNat()` / `(hi - lo).toNat()`
2. **Auto-published loop monotonicity & bound lemmas:** When lifting a `while`
   or `for` loop, automatically prove and expose lightweight postconditions for
   monotone state variables (checked once by induction on the loop's own
   `decreases` measure, discharged by `omega`/`bv_omega`/`cs_grind`):
   - `i_start <= i_end` (when every continuing path increments `i`)
   - `i_start <= n → i_end <= n` (when guard is `i < n` and step increments by 1)
   - `i_end <= i_start` (when every continuing path decrements `i`)
   Then feed those facts automatically into enclosing loops' termination
   obligations (and into in-scope bounds checks).

## Done when

- The natural `lex_tokens` nested `while i < n` loop checks without any fake
  fuel counter and without `on ?dec1 := ...`.
- Standard `while i < n` / `while 0 < left` loops check without explicit
  `decreases` clauses, with existing explicit `decreases` still supported.

## Related
- [[owned-ergonomics-and-magick]]
- [[owned-u64-indexing-auto-bounds]]

## Log

- 2026-12-04: Built (docs/language/sequencing-surface-design.md §5.3.1):

  - **Inferred `decreases`** (`crates/syntax/src/loop_measure.rs`): a `while`
    with no `decreases`, a body that binds nothing, and a test (or conjunct)
    `a < b` with `a` raised (or `b` lowered) on every pass that goes round is
    a measured loop: `n - i` / `k` / `hi - lo`, read at the local's type
    (`Nat` bare, `Int` and words `.toNat()`; over a word only where no pass
    can step past the bound). Otherwise it stays the carrier's loop, and the
    pure-code refusal names what was not inferred. Explicit `decreases`
    unchanged.
  - **Kept facts**: a `while` nested in one whose measure reads a local it
    moves monotonically gets the invariant `__startN <= i` (and `i <= n` where
    it keeps the bound), and a branch holding it is lowered in tail position
    so the facts reach the outer decrease. The closer now releases squashed
    facts around a lifted loop's found fact/decrease and introduces an
    implication's premise.
  - The nested scanner from this issue checks in a pure `fn` with no measures
    written, and with the measures written, without fuel or `on ?dec`
    (`lib/_tests/std/core/loop_auto_decreases_tests.hthr`, with refusal
    controls; parse-level facts in `crates/syntax/tests/loop_auto_decreases.rs`).

  Not built: on the lifted `f::run` path (`runtime fn` loops with facts,
  `owned fn`) the outer decrease does not read the nested loop's facts yet —
  split out as [[loop-nested-facts-on-lifted-run-path]]. Simple inferred loops
  do check there (`count_up` in `runtime_lifted_loops_tests.hthr`).
