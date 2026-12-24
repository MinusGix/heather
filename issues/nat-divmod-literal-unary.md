---
title: Nat % and / on literals run a successor at a time: n % 2^32 on a 32-bit literal is out of kernel fuel
status: closed
labels: [kernel,perf,stdlib]
area: kernel
created: 2026-12-03
updated: 2026-12-24
---

`4294967295 % Nat::pow(2, 32) = 4294967295 { refl }` is out of kernel fuel:
`Nat::mod` and `Nat::div` are `Nat::divmod`, a recursion a successor of the
dividend at a time, and the evaluator's run folding
([[succ-chain-numbers-fold-unary]]: `same`, `leb`, `sub`, `add`) does not
cover it. `(BitVec::ofNat(4294967295, n := 32)).toNat()` is the same number
at once.

Met in placement: a literal's word was spelled `n % Nat::pow(2, bits)`, so
an `owned fn` with a 32-bit constant (`x.complement()`, reflected as the
xor with `0xFFFFFFFF`; SHA-256's round constants) was out of fuel in its
`refl` placement, run and lowering. Placement now spells it
`lit_word(bits, n) = BitVec::ofNat(n).toNat()`
([[ownership-bitwise-shift-prims]]); anything else that writes `%` or `/`
over machine-sized literals and wants a `refl` will meet the same wall.

Wanted: `divmod` over two literals folded the way `sub` is (`Nat::ldiv`
in nat.hthr is a logarithmic one to build on), or `%` / `/` designated at a
logarithmic definition with `divmod_spec` kept as its law.

## Log

- 2026-12-03: Looked at fixing at the root. `/` and `%` are `divmod`'s (nat.hthr ~518), and `div_mul_add_mod` / `mod_lt` (~789) read that definition; the logarithmic `Nat::ldiv` (~2157) and its spec (`ldiv_spec`, `ldiv_div` / `ldiv_mod` by `div_mod_unique`) sit after ~1400 lines of lemmas that themselves use `/` and `%`. Redefining `/` at `ldiv` therefore means moving `ldiv`, its spec and the lemmas the spec needs ahead of `divmod`'s laws, then re-deriving those laws from `ldiv_spec` — a reorder of most of nat.hthr, not a local change, so it is left for its own round. A kernel case is out (crates/kernel/DESIGN.md: a state machine's cost is answered in the library). The hot path is fixed: placement spells literal words `lit_word` (BitVec), and the remaining `%` / `/` on native paths take small counts or ids; `Int` already divides by `ldiv`. Callers that need a big literal quotient by `refl` should write `ldiv` and rewrite by `ldiv_div` / `ldiv_mod`.
- 2026-12-24: Closed: done. 4294967295 % 2^32 and 2^130 % 2^65 check by Refl(). Run on 2026-12-24; crates/k1-arena/src/nat.rs, docs/kernel/k1-fast-kernel-design.md §4
