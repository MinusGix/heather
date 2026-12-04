---
title: owned fn surface ergonomics: else if, +=/-=, byte char literals, retiring .eq_bit / .unsigned_lt_bit, continue/return
status: open
labels: [language,ownership,ergonomics,surface]
area: language
milestone: [lang-sequencing,nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Writing imperative `owned fn` programs (`examples/owned-native/filters.hthr`,
`kernels.hthr`, `lex_tokens`) currently accumulates substantial surface noise
compared to ordinary imperative code:

1. **`.eq_bit` / `.unsigned_lt_bit` vs `=` / `==` / `<` / `<=`:**
   - `if k = 0` already works in simple `if`s, yet boolean expressions (`||`,
     `&&`, `!`, helper predicates like `is_space`) force `.eq_bit(32)` and
     `(0: u64).unsigned_lt_bit(n)` because `=` is `Type` (`Prop`), not `Bool`.
   - Wanted: decide cleanly how `==` / `!=` / `<` / `<=` work uniformly in both
     `if` conditions and boolean expressions (`&&`/`||`/`!`) over words (or via
     a `DecEq` / decidable-prop boolean coercion), retiring `.eq_bit` and
     `.unsigned_lt_bit` from user code.
2. **`else if` chains:** eliminate deeply nested `else { if ... { } else { if ... } }` ladders.
3. **Compound assignment (`+=`, `-=`, `*=`, `|=`, `&=`, `^=`):** desugar `x += e;` to `x := x + e;`.
4. **Byte character literals (`b'a'`, `b' '`, `b'\t'`, `b'\n'`):** eliminate magic ASCII numbers (`97`, `122`, `32`, `9`, `48`, `58`) in lexers and text tools.
5. **Loop/function control flow (`continue` and early `return`):** alongside `break`, so guard-clause style code doesn't require deep `else` nesting.

## Done when

- `examples/owned-native/filters.hthr` and `kernels.hthr` (and `lex_tokens`)
  can be written with zero `.eq_bit` / `.unsigned_lt_bit` calls, using
  `else if`, `+=`/`-=`, and byte char literals.

## Related
- [[owned-ergonomics-and-magick]]
- [[owned-u64-indexing-auto-bounds]]
