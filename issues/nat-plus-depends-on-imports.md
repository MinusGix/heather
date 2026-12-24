---
title: "Which side `+` on ℕ computes from depends on the imports"
status: open
labels: [elaboration, surface]
area: language
created: 2026-12-24
updated: 2026-12-24
---

An import changes which sums `Refl()` accepts:

| Claim | no import | `import std::num::nat` |
|---|---|---|
| `n + 1 = Succ(n)` | yes | no |
| `n + 0 = n` | yes | no |
| `n + Succ(m) = Succ(n + m)` | yes | no |
| `1 + n = Succ(n)` | no | yes |
| `0 + n = n` | no | yes |
| `Succ(n) + m = Succ(n + m)` | no | yes |

`std::core::condition` has the same effect as `std::num::nat`. The library almost
always imports one of them, so there `n + 1` isn't `Succ(n)` by computation, though the pattern
`n + 1` in a `match` means `Succ(n)`.

So a function that recurses on a number has no equation at `n + 1`:

```heather
import std::num::nat;

fn f(n: ℕ) → ℕ { match n { 0 => 0, _ + 1 with (r) => r + 2 } }

theorem step(n: ℕ): f(n + 1) = f(n) + 2 { Refl() }        // refused
theorem step(n: ℕ): f(Succ(n)) = f(n) + 2 { Refl() }      // fine
```

The message, "`Refl()` proves an equality only when both sides compute to the same
value", doesn't say that `n + 1` is the reason. `ground` has the same gap: with
`f` given, it stops at `n + 1 == Succ(?a)`.

Done when there is one `+`, `n + 1` and `Succ(n)` are equal by computation, and the
table above doesn't depend on imports. People write `n + 1`, so the version that recurses
on the right number is the one to keep.

`*` had a similar problem: [[nat-times-sealed-in-refl]].

## Log

- 2026-12-24: Met in `lib/std/data/heap/min_heap.hthr` (`take_succ` says `Succ(n)`) and in `leftist.hthr`, which stores `Succ(t.rank())`.
  Tried on every row of the table with the `heather` of `claude/blissful-goodall-qb1x8u`. Not tried on `master`, but `rat_step` in
  `lib/std/num/rat.hthr` proves `n + 1 == Succ(n)` with `omega`.
- 2026-12-24: In `Matrix::semiring` of [matrix.hthr](../lib/std/linear/matrix.hthr): `K.of_nat(c + 1)` was wanted, and `K.of_nat_succ(c)` proves it only for `K.of_nat(Succ(c))`. The smallest form is `theorem t(f: ℕ → ℕ, c: ℕ, h: f(Succ(c)) = 0): f(c + 1) = 0 { h }`, refused with `import std::num;`.
- 2026-12-24: It hurts more when the number stands in the type of a proof. In [trial 6](../docs/library/matrices/6-no-junk.hthr), where an entry asks for `∥i < m∥`, a matrix with one more column is `Matrix<K, m, Succ(n)>` throughout, since after `match n { … k + 1 => … }` the proofs are about `Succ(k)`.
