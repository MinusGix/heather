---
title: Nat `*` still refuses to compute under `Refl()`, though the kernel multiplies directly
status: open
labels: [frontend, elaboration, ask-minus]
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

- 2026-12-24: More cases, from `lib/std/cost`. `theorem t: ∑ i < 10, 2 ^ i * (1000 / 2 ^ i) = 9120 { Refl() }` is refused, and checks with `mul(2 ^ i, 1000 / 2 ^ i)`. The same choice is in definitions: `growth.hthr` says `mul(c, factor)` where a bound starts, and the program in `growing_vector.hthr` says `n + n` instead of `2 * n`, so that an example about it computes. The library's `K.of_nat_mul` is about `mul`, so it doesn't fit a goal with `*` ([[ring-of-nat-of-a-product]]).
