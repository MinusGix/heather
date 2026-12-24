---
title: "ring on Nat: function calls as unknowns, and equations"
status: closed
labels: [k1, tactics, lost-in-cutover]
area: tactics
milestone: [tac-arith]
created: 2026-12-21
updated: 2026-12-24
---

`ring` on `Nat` refuses a goal that mentions a function:

```heather
theorem t(f: Nat → Nat, k: Nat): 2 * (f(k) + 1) = 2 * f(k) + 2 { by ring }
```

    error: ring expected a Nat polynomial

The same goal passes on `Int`, on words, and in any `CommRing`, and here `by omega` proves it. With a product such as
`f(k) * (k + 1)` neither does. `ring(h)`, which uses an equation, fails on `Nat` too: "`ring` can use equations for a type
with a `CommRing` instance, and there is none here". The old `ring` did both.

What isn't `+`, `*`, `^` or a number should be an unknown, the same term twice being the same unknown. Then
`next` in `examples/first-steps/sums.hthr` needs no extra lemma, and the note in the proof guide can go.

## From the audit of 2026-12-24

- The audit counts `ring` 707 times in 71 files, 258 of them with equations, `ring(h)`. On `Nat`, `Int` and words `ring(h)` is refused: "`ring` can use equations for a type with a `CommRing` instance, and there is none here". `examples/first-steps/sums.hthr` needs a helper theorem and a `calc` for what was `ring(k.triangle_closed())`.
- The old one also read maps between number types (`Rat::ofInt(a + b)`) and cleared denominators.

## Log

- 2026-12-24: Met again in `lib/std/finite/product.hthr`: `len(ys) + len(t) * len(ys) = Succ(len(t)) * len(ys)` is refused, and is proved for variables first (`List::len_pairs`).
- 2026-12-24: Three more that `by ring` refuses on `Nat` with "ring expected a Nat polynomial", found with `lib/std/cost/merge_sort.hthr`:

  ```heather
  theorem a(n: ℕ, more: List<ℕ>): len(Cons(n, more)) * (2 * n) = 2 * n + len(more) * (2 * n) { by ring }
  theorem b(n: ℕ, more: List<ℕ>): Succ(len(more)) * n = n + len(more) * n { by ring }
  theorem c(m, n: ℕ): mul(m, n + 1) = m * n + m { by ring }
  ```

  Powers are [[powers-on-nat]]. Unknowns that differ only in how their parts are written are [[ring-compares-unknowns-by-spelling]].
- 2026-12-24: `by ring(h)` works on `Int` once `std::num::int::ring` is imported, and on `Mod(n)`. That `ring` takes only letters on `Nat`
  led to lemmas in [lib/std/number](../lib/std/number/README.md) such as `times_comm` and `mul_next`, which only state a line of algebra.
- 2026-12-24: Done. What isn't `+`, `*`, `^` or a number is an unknown on `Nat`, and `ring(h, g)` uses equations there. All the examples above check, also `mul(m, n + 1) = m * n + m`. If the names alone don't do it, `ring` looks into definitions, so `examples/first-steps/sums.hthr` is `by ring(triangle_closed(k))`.
