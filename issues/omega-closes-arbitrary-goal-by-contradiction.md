---
title: "omega: read every statement about numbers"
status: open
labels: [tactics, omega, ergonomics, proofs, lost-in-cutover]
area: tactics
created: 2026-12-08
updated: 2026-12-25
milestone: [tac-arith]
---

`omega` reads single linear facts and proves single linear goals about `Nat`. The old one also took
statements joined by `∧ ∨ ↔ →`, tests that return a `Bool`, whole numbers, and any goal at all when the
facts contradict each other. The old library wrote `false_elim(omega(…))` 155 times to get around the last one.

Tried on 2026-12-24, each as a theorem proved `by omega`:

| Goal | Today |
|---|---|
| `a < b, b < a ⊢ xs = Nil` | "unsupported goal or hypothesis (expected linear Nat arithmetic)" |
| `⊢ a < b ∨ b <= a` | the same message |
| `⊢ a < b ↔ a + 1 <= b`, and a goal with `∧` | the same message |
| `a < 3 → b < 5, a < 2 ⊢ b < 6` | "counterexample", which is false: the first fact was left out |
| `∃ k, a = k + 3 ⊢ 2 < a` | the same |
| `(leb(a, 8) && leb(b, 8)) = true ⊢ b <= 8` | the same |
| `(if b { 1 } else { 2 }) < 3` | the same |
| `(if b { n } else { n + 1 }) < 3 ⊢ n < 3`, also in an arm of `match b` | the same: the `if` isn't computed even when `b` is known |
| `a, b: Int, a <= b ⊢ a <= b + 1` | "Int order: Unsupported" (`linarith` proves it) |
| `a, b: Int ⊢ a - b + b = a` | "unsupported" (`ring` proves it) |
| `omega(h, g)` | "omega takes no arguments" |

These work: a hypothesis with `∨` or `¬`, six facts joined by `∧`, `≠`, `max`, `min`, `len(xs)` in each
arm of a match, `f(k)` and `k * (k + 1)` as unknowns, and opening a definition such as `(b + 4 - a) % 4`.

`by ground()` proves many of the goals in the table (contradictions, `↔`, `∧`, `→`, tests with `leb`, also
`all_fit([a, b, c]) = true` when given `all_fit`), but not `a < b ∨ b <= a`.

## Wanted

- Every row above passes.
- `omega(h, g)` adds facts, like `linarith(h, g)`. The old library used it on 5,921 lines. A trial of 473 chains of `Nat` and `Int` steps in the
  library had 155 that `omega` proves; most of the others lacked a fact from a lemma
  (`docs/language/working-on-goals-design.md`, section 4).
- A hypothesis that `omega` can't read is named in the message, and the message doesn't say "counterexample" then.
- A guard `match n { Zero => true, Succ(_) => leb(4, n) }` gives both cases, and a function over a list
  literal is followed to its last element.

Division and large numbers are in [[omega-div-mod-goal-cost]].

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-closes-arbitrary-goal-by-contradiction.md`.

## From merged issues

- [[omega-guard-opens-recursion-and-case-arms]]: A test inside the arm of a match that is already decided, such as `match Some(p) { None => false, Some(p) => … && leb(len(args), 6) }`, has to be read too: the old proofs about call layouts needed `len(args) <= 6` from it.
- [[omega-guard-reads-nat-match]]: The float format needed `F.half() <= mag` from `(match bexp { Zero => true, Succ(_) => leb(F.half(), mag) }) = true` and `0 < bexp`.

## From the audit of 2026-12-24

- The audit counts `omega` 11,771 times in 617 files, and `omega(facts)` 5,921 times in 301 of them. Old code: `crates/elab/src/omega.rs` and `omega_cert.rs`, 10,700 lines together. Taking extra facts is the small part; `<`, `+`, `-` and constant factors on `Int` the medium one.

## Log

- 2026-12-24: Two more rows for `Int`, both "unsupported goal or hypothesis": `(OfNat(n): Int) < OfNat(Succ(n))` and `(NegSucc(n): Int) < OfNat(0)`. Three bugs that look like missing rows have issues: a goal in an arm with braces ([[arm-in-a-block-loses-its-order]]), a `λ` or a pair around a `%` ([[omega-opens-no-redex-with-a-remainder]]), and an argument for an open proposition ([[tactic-under-an-unknown-proposition]]).
- 2026-12-24: Words, from the running time of loops in compiled code (`lib/std/cost/native`). There a test is a `Bool`:

  | Goal | `omega` | `ground` |
  |---|---|---|
  | `a.unsigned_lt_bit(b) = true ⊢ a.toNat() < b.toNat()` | "counterexample", which is false | yes |
  | `(lo < hi && hi <= n) = true ⊢ lo.toNat() < n.toNat()` | the same | yes |
  | `i < n ⊢ (n - (i + 1)).toNat() < (n - i).toNat()` | yes | no |
  | `i.unsigned_lt_bit(n) = true ⊢ (n - (i + 1)).toNat() < (n - i).toNat()` | "counterexample" | no |
  | `⊢ (BitVec::ofNat(n): u64).toNat() <= n` | "counterexample", though it proves `… < 2^64` | yes |

  The fourth row is what every loop with a counter needs: `omega` knows subtraction, `ground` knows the test, and neither knows both. `is_below` in `lib/std/cost/native/function.hthr` is the step between them.
- 2026-12-25: The first row of the table passes: any goal, if the facts contradict each other.
