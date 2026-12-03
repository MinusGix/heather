---
title: Nat % and / on literals run a successor at a time: n % 2^32 on a 32-bit literal is out of kernel fuel
status: open
labels: [kernel,perf,stdlib]
area: kernel
created: 2026-12-03
updated: 2026-12-03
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
