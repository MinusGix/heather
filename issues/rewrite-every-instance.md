---
title: "rw: all instances, one step of computing, and inside ∧ ∨ → ↔"
status: open
labels: [tactics, proofs, performance, ergonomics, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-10-26
updated: 2026-12-24
---

`rw(h); p` changes every place of the goal along `h: a = b` or `h: a ≈ b`, also under a `λ`, and `rw(h) in q;` changes a
hypothesis (`docs/language/working-on-goals-design.md`, section 3). It was built in December 2026 ([[rewrite-on-any-goal]]).
These still fail, tried on 2026-12-24:

| Situation | Today |
|---|---|
| `h: ∀ x, f(x) = x ⊢ g(f(f(f(a)))) = g(a)` with `rw(h)` | one `x` is chosen, so `g(f(f(a)))` is left. `rw(h, h, h)` or `by ground(h)` work |
| `idr(N(a, b)) = N(a, b)` with `rw(ok(a), ok(b))`, where `idr(N(a, b))` computes to `N(idr(a), idr(b))` | "rw found no `idr(a)` in the goal". `by ground(idr, ok(a), ok(b))` works |
| `h: a ≈ b ⊢ a <= c ∧ c <= a`, and the same with `↔`, `∨`, `→`, `∃` | "no theorem says that this respects `≈`". Split the goal first |
| `h: P ↔ Q ⊢ P ∧ R` | "rw takes proofs of `=` and `≈`" |
| `h: ∀ n, P(n) ↔ Q(n), p: Q(a) ⊢ P(a)` | neither `rw` nor `ground` |
| a law about every `K: OrderedRing` used in a goal about `Rat` | "rw found no `a + b` in the goal", though the goal shows `a + b` |
| `k(a, a)` with one theorem for each argument of `k` | only one of the two changes. One theorem about both arguments works |

## Wanted

1. A rule `∀ x, …` changes all its instances in one go. If that could run forever (`x + y = y + x`), it says so.
2. If `a` isn't in the goal, `rw` also looks at what the calls in it compute to in one step.
3. `rw` along `≈` goes into `∧ ∨ → ↔ ∃`: their theorems are known and need no `register`.
4. `P ↔ Q` is a rule like an equation.
5. Two operations are the same if their instance is known and computes to it, so a law of a class applies to `Rat` and to `x.clone()`.
6. Two changed arguments go one after the other if there is no theorem about both.

### `P ↔ Q` as a rule: two small examples

For the thread on the editor, which has `rw`. Tried on 2026-12-24:

```heather
theorem one(P, Q, R: Sort, h: P ↔ Q, r: Q ∧ R): P ∧ R {
    rw(h);                                              // rw takes proofs of `=` and `≈`, and this proves `P ↔ Q`
    r
}

theorem two(P, Q: ℕ → Sort, h: ∀ n: ℕ, P(n) ↔ Q(n), a: ℕ, q: ¬Q(a)): ¬P(a) {
    rw(h(a));                                           // the same
    q
}
```

It decides how the laws of the finite sets can be written. `(s ∪ t).has(a) = (s.has(a) || t.has(a))` is an equation of two tests, and `a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t` would read better. 32 lines of `lib/std/finite` and `lib/std/graph`
use such a law with `rw` (`size_step` in `shortest.hthr` has four in one `rw`), so all of them would have to change. [[bool-as-proposition]] counts 41 theorems that say `↔` between tests.

Decided: `rw` doesn't count places. When only one should change, write a step of `calc` or a `have`.

Laws that say that a function respects `≈` are found by `register rw name;` or in scope. Generating them is [[setoid-auto-lifting]].

The text before the move to K1: `git show legacy-final-2026-12:issues/rewrite-every-instance.md`.

## From merged issues

- [[rewrite-by-ih-after-unfolding]]: This is the usual shape of an induction proof: the arm for `N(a, b)` has the goal about `f(N(a, b))`, and the hypotheses are about `f(a)` and `f(b)`.
- [[rewrite-inherited-field-head]]: The first case was `x.clone() + y = x + y` with a law stated in a class that extends the one that `clone` comes from.
- [[rewrite-setoid-iff-goals]]: For `P ↔ Q` each direction uses the change once forward and once backward, so the relation has to be symmetric.
- [[rewrite-setoid-sequenced-arguments]]: The same holds for a `λ` beside an argument and for two parts of a constructor.

## From the audit of 2026-12-24

- The audit counts `rewrite(…)` 3,286 times in 399 files, `in :=` 889 times and `at :=` 69 times. `in`, `≈`, goals that aren't equations and the statement form work today. Choosing several places, `at := [0, 2]`, doesn't.

## Log

- 2026-12-24: A `λ` that is applied hides what `rw` looks for: `h: f(b) = c ⊢ (|x: ℕ| f(x) + 1)(b) = c + 1` with `rw(h)` says "rw found no `f(b)` in the goal". Such goals come from every lemma that takes a predicate, as the rules for loops do. The second point under Wanted would cover it. A beta step alone is enough here.
- 2026-12-24: `rw(len_map(_, _))` in the goal `len(xs) + 1 = len(map(xs, f)) + 1` leaves `len(?6) + 1 == len(map(xs, f)) + 1`, with a hole in it, and the next `by omega` then says "tactic needs a fully resolved goal". `rw(len_map(xs, _))` works.
