---
title: Nat % and / on literals run a successor at a time: n % 2^32 on a 32-bit literal is out of kernel fuel
status: closed
labels: [kernel,perf,stdlib]
area: kernel
created: 2026-12-03
updated: 2026-12-19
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

## Fix (2026-12-19)

The second route: `/` and `%` are `ldiv`'s. `Nat::divmod(n, d)` answers a
zero dividend (`MkDivMod(0, 0)`) and a zero divisor (`MkDivMod(0, n)`)
before anything else, as the unary one did, so `0 / d` and `0 % d` still
reduce at an open divisor and `div_zero` / `mod_zero` are still `refl`; at
two successors it is `n.ldiv(d)`. `div` and `mod` project it as before,
`divmod_spec` is `ldiv_spec` there, and `div_mul_add_mod` / `mod_lt` and
everything after them are unchanged. A `b`-bit dividend is `b` steps.

Not a kernel fold: `crates/kernel/DESIGN.md`'s acceleration policy admits
representation changes (runs) and strategy changes, and names division's
state machine as a cost the library answers; a `divmod` fold would be a
kernel case for one definition's spelling (the kind retired on
2026-09-09, [[nat-run-algebra-primitives]]), trusted code with an
adequacy argument of its own, where the library already had a
logarithmic definition with its proof.

The reorder the 2026-12-03 entry expected was small. `ldiv_spec`'s
dependency closure is halving (`half`, `half_le`, `half_add_le`,
`le_succ_half_add`, `half_succ_le`, `mul_two`), `low_bit`,
`add_mul_distr`, and sum and order lemmas that already sat before the
division kit; none uses `/` or `%`. Halving and `ldiv` with its proof
now sit right after `scaled_le`, followed by `divmod`, the designations,
`divmod_spec`, the Euclidean laws and `Divides`; `add_mul_distr` joined
the product section. Nothing else moved.

Tests (`lib/_tests/std/num/nat_tests.hthr`): `mod_word`
(`4294967295 % 2^32`), `div_word` (`(2^64 - 1) / 2^32`), `div_wide` and
`mod_wide` (`(10^40 + 7) / 3` and `% 3`) by `refl`, and the negative
controls `mod_word_not` and `div_wide_not`. On master `a7aa46b` the first
and fourth run out of kernel fuel; now each checks in about a tenth of a
second over a warm cache.

## Not done

- `lit_word` (placement, [[ownership-bitwise-shift-prims]]) still reads a
  literal's word through `BitVec::ofNat`. It is not marked as this
  issue's workaround, it short-circuits small 64-bit literals for K0
  replay as well, and its proofs and certificates are stated over the
  word, so it stays.
- `lib/x86/` (`Bits::udiv`, `Nat::log2` by doubling) is not on master;
  its `[[nat-divmod-literal-unary]]` markers go where that copy lands.
- `Int::divmod`, `Rat::floor_nat` and the float rounding still call
  `ldiv` directly, their proofs reading `ldiv_spec`; they could write
  `divmod` now, which changes nothing they compute.

## Log

- 2026-12-03: Looked at fixing at the root. `/` and `%` are `divmod`'s (nat.hthr ~518), and `div_mul_add_mod` / `mod_lt` (~789) read that definition; the logarithmic `Nat::ldiv` (~2157) and its spec (`ldiv_spec`, `ldiv_div` / `ldiv_mod` by `div_mod_unique`) sit after ~1400 lines of lemmas that themselves use `/` and `%`. Redefining `/` at `ldiv` therefore means moving `ldiv`, its spec and the lemmas the spec needs ahead of `divmod`'s laws, then re-deriving those laws from `ldiv_spec` — a reorder of most of nat.hthr, not a local change, so it is left for its own round. A kernel case is out (crates/kernel/DESIGN.md: a state machine's cost is answered in the library). The hot path is fixed: placement spells literal words `lit_word` (BitVec), and the remaining `%` / `/` on native paths take small counts or ids; `Int` already divides by `ldiv`. Callers that need a big literal quotient by `refl` should write `ldiv` and rewrite by `ldiv_div` / `ldiv_mod`.
- 2026-12-19: Fixed at the root, the second route (see Fix): `/` and `%` are `ldiv`'s through `Nat::divmod`, `divmod_spec` read off `ldiv_spec`; halving and `ldiv` with its proof moved ahead of the Euclidean laws, nothing else. `refl` divides a word, its mask and a 133-bit dividend in about 0.1 s (out of fuel on master a7aa46b). Plain `scripts/test` on ec03ded: 5106 passed, 1 failed (check.rs `the_cache_dir_variable_moves_the_default_store`, which passes isolated and in a re-run of check/library/eval, 68 passed); a per-folder library check with the release binary, all 43 folders ok; `perf ab --source-patch` over bit_tree, static_btree, cutsat_cert and decimal shows no change (counters within 0.5%). No `[[nat-divmod-literal-unary]]` markers exist on master; `lib/x86/` has not landed.
