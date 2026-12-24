---
title: "linarith and nlinarith: multiply facts, and prove anything from a contradiction"
status: open
labels: [k1, tactics, lost-in-cutover]
area: tactics
milestone: [tac-arith]
created: 2026-12-22
updated: 2026-12-24
---

`linarith` adds facts up. It doesn't multiply them, and nothing else does. The old checker had `nlinarith`, which
multiplied pairs of facts and added squares, and `linarith` cleared positive denominators.

| Goal | Today |
|---|---|
| `0 <= x, 0 <= y ⊢ 0 <= x * y` | "linarith failed". `linarith(K.mul_nonneg(h, g))` works |
| `x * y + x * y <= x * x + y * y` | fails. `linarith(K.square_nonneg(x - y))` works |
| `0 < d, x * d <= d ⊢ x <= 1` | fails |
| `0 <= x, x <= a, 0 <= y, y <= b ⊢ x * y <= a * b` | fails |
| any goal `P` that isn't about order, from `a < b, b < a` | "linarith endpoint mismatch, expected P" |

`ring` and `linarith` themselves work for any class with the laws (`CommRing`, `OrderedRing`, a plain `Order`).

## Wanted

- `by nlinarith` proves the first four rows, and takes hints like `linarith`. It multiplies each pair of facts,
  and tries the squares of the differences that occur in the goal.
- `linarith` proves anything from facts that contradict each other.
- `0 < x`, `0 <= x * y + z^2` and the like, which follow from the signs of the parts, belong to `positivity`
  ([[positivity-evidence]], `docs/language/division-design.md`).

More rows aren't a problem: `linarith` finds its factors by exact simplex (`crates/k1-tactics/src/farkas.rs`).

## Later, when a goal needs it

- **Squares nobody would guess.** `x^4 - 2x²y + y² + x²` is `(x² - y)² + x²`. A command outside the checker could
  find such squares numerically, round them, test them exactly and print `nlinarith(…)` to paste. The solver
  must never run as part of a check, so that every machine gets the same answer.

Old text: `git show legacy-final-2026-12:docs/tactics/nonlinear-arithmetic-design.md`.

## From merged issues

- [[sos-certificate-oracle]]: Such a search is called `psatz` in Coq and `sos` in HOL Light and Isabelle. The first goal that `nlinarith` refuses with a short list of hints is the time to build it. A pure Rust solver such as Clarabel would do.

## From the audit of 2026-12-24

- The audit counts `linarith` 1,045 times in 50 files, `nlinarith` 63 times in 6 and `positivity` twice. Old code: `crates/elab/src/linarith.rs`.
- `b <= a ⊢ ¬(a < b)` fails with "endpoint mismatch", although a premise of that form is read. That is a small fix.

## Log

- 2026-12-24: Another row, from `lib/std/cost/recurrence.hthr`: `x ≈ y ⊢ c * x <= c * y` with `linarith(h)` fails. An equation may be multiplied by anything, so no sign is needed. `3 * x <= 3 * y` works, and so does `linarith((by ring(h): c * x ≈ c * y))`. Two proofs for one `x⁻¹` are [[linarith-two-proofs-of-one-inverse]].
