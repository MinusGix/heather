---
title: Let ring treat function applications as unknowns
status: open
labels: [k1,tactics]
area: tactics
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

On K1, `by ring` refuses a goal that mentions a function application:

```text
fn tri(n: Nat) -> Nat { match n { Zero => 0, Succ(k) => tri(k) + Succ(k) } }
theorem t(k: Nat): 2 * (tri(k) + 1) == 2 * tri(k) + 2 = by ring;
error: ring expected a Nat polynomial
```

`omega` has the same limit on products such as `k * (k + 1)`. The workaround
is a lemma over a plain variable, which is then applied. See `next` in
`examples/first-steps/sums.hthr`. Abstracting maximal non-arithmetic terms to
fresh variables before reflection would remove it. When this lands, simplify
that example and the note in `docs/proof-guide.md`.

## Log

- 2026-12-24: Also `f(a) * 2 = 2 * f(a)`, and `by ring(h)` with an equation on `ℕ` ("there is no `CommRing` instance here"). For `Mod(n)` and `Int` both work.
  In [lib/std/number](../lib/std/number/README.md) this led to lemmas such as `times_comm` and `mul_next`, which only state a line of algebra.
