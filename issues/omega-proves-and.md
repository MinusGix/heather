---
title: omega should prove P ∧ Q
status: closed
labels: [omega,tactics,lost-in-cutover]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num;

theorem t(i, m: ℕ, h: i < m): i < m ∧ 0 < m { by omega }
```

> omega: unsupported goal or hypothesis (expected linear Nat arithmetic)

With `⟨by omega, by omega⟩` it checks. As a hypothesis, `∧` works already.

It matters where `omega` runs by itself: in `p: i < m ∧ j < n := by omega`, and in the bound of `xs[i]`. A type with two numbers as
its position, such as a matrix, has such a bound. `instance Operator::Index<Matrix<m, n, K>, Pair<ℕ, ℕ>, K>` can be declared today, and each use of
`A[(i, j)]` is refused for this reason alone.

The toolchain before K1 could do it, and `∨`, `→` and `↔` too: [[omega-goal-connectives]].

## Done

2026-12-24: `omega` proves both halves, also where a name stands for the `∧`, and the message is about the half that failed. The tests are in
`crates/k1-cli/tests/goals.hthr`. A hypothesis that is an `∧` by a name, `fn Inside(i, m: ℕ) → Sort { i < m ∧ 0 < m }`, is still not read.
