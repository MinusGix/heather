---
title: Nat `*` still refuses to compute under `Refl()`, though the kernel multiplies directly
status: open
labels: [frontend, elaboration]
area: tactics
created: 2026-12-21
updated: 2026-12-24
---

With only `std::num::nat` imported, `theorem t: 3 * 5 == 15 { Refl() }` is refused:
"Nat `*` does not compute here. Use `by ring`, or `by omega` for literals". The same
claim checks as `mul(3, 5) == 15`, and `*` computes when it goes through a class
instance, as in `lib/x86`.

`*` was sealed when multiplication was unary, so that a proof couldn't start a huge
computation by accident. The fast kernel now multiplies numbers of any size
directly, also when the function arrives as a value, so the reason is mostly gone.

Decide whether `*` should compute. If so, check what `ring`, `omega` and `simp` rely
on, since they match on the sealed operator (`arith_op` in
`crates/elab-v2-arena/src/tactics.rs`).

## Log

- 2026-12-24: Writing [lib/std/number](../lib/std/number/README.md) needed both products. A function that should be evaluated has to say `mul(a, b)`,
  its theorem says `a * b`, and `rw(Nat::mul_eq(a, b))` goes between them, on 29 lines. `/`, `%` and `^` compute, and so does `*` from
  `Semiring<Nat>`, so `x ^ (a * b)` and `x ^ mul(a, b)` are different to `ring`. With one product all of this goes away.
- 2026-12-24: Minus decided: one product, and `*` computes. The thread of the notation builds it, before the spelling pass.
- 2026-12-24: Met in `lib/std/data/tree/balanced.hthr`. With `3 * r.weight() < l.weight()` in the function that balances a tree, `Refl()` can't run any program that uses a map. It says `n + n + n` instead (`Tree::triple`). And `4 ^ Succ(n) = 4 * 4 ^ n` needs `times_eq_mul` (`pow_succ` in `tree/depth.hthr`), because `^` is made with `mul`.
