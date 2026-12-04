---
title: Loops: auto-infer common decreases measures and auto-publish inner-loop monotonicity/bounds
status: open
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
