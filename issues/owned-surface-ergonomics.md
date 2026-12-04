---
title: owned fn surface ergonomics: else if, +=/-=, byte char literals, retiring .eq_bit / .unsigned_lt_bit, continue/return
status: closed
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

## Log

- 2026-12-04: Landed. Already there before this round: `else if` chains (`Parser::if_expr`), byte character literals `b'a'` as `u8` numerals (lexer, Heather scanner and elaborator), `continue` in `for` and measured `while`, guard-clause `return`, and relations decided as `&&`/`||`/`!` operands (`97 <= b && b <= 122`). New: (1) `a == b` is the equation `a = b` on the relation rung (`≠`'s), so `b == b' ' || b == b'\t'` is two tests; `=` stays the looser rung (`x && True = x`), and no new token (`EqEq` was lexed, only refused); (2) a relation as written checked where a `Bool` is expected is its decision `decide_bit<…>()` ([[bool-from-decidable-prop]]), so `fn is_nl(b: u8) → Bool { b == b'\n' }` and `0 < n` need no `.eq_bit`/`.unsigned_lt_bit`; (3) compound assignment `+= -= *= |= &= ⊕=` desugars to `x := x op e` at any place (`^=` refused: `^` is a power), read as the operator token tight against `=`, so the lexer, the linked scanner and the formatter's token stream are unchanged (the formatter keeps the pair tight); tree-sitter grammar updated. Dogfood: `examples/owned-native/filters.hthr` and `kernels.hthr` have no `.eq_bit`/`.unsigned_lt_bit`, use `else if`, `+=`/`-=`/`*=` and byte literals, and all compile and certify with `compile-owned` (crates/cli/tests/native_owned.rs). Not done, filed: ASCII `!=` ([[bang-eq-ascii-ne]]: a scanner renumbering), `return` from inside an owned loop ([[owned-return-inside-loops]]). `lex_tokens` is not in the repo; the surface of its idealized form (docs/native/owned-ergonomics-and-magick-roadmap.md §2) is all here, and what it still lacks is the other roadmap items (`u64` indexing, auto `decreases`, `Vec`).
