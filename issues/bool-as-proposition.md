---
title: "`g.edge(a, b)` as a statement, without `= true`"
status: open
labels: [syntax,notation,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A *proposition* is something that one proves, such as `a < b`. A *test* computes `true` or `false`, such as `g.edge(a, b)` in a graph. To say in a theorem that a
test comes out true, one has to write `= true`:

```heather
theorem ends(g: Graph<V>, { a, b: V }, h: g.edge(a, b) = true): g.nodes.has(a) = true ∧ g.nodes.has(b) = true
theorem all_iff(s: FinSet<A>, p: A → Bool): s.all(p) = true ↔ (∀ a: A, s.has(a) = true → p(a) = true)
```

Minus, 24 December 2026: "I'm unsure on `s.has(a) = true`, why not `s.Has(a)`? Or are we standardizing on a particular setup?", and "ideally we would rarely have to think of the distinction
for these obviously decidable props". Minus agreed to the proposal below the same day: "sounds good!"

## Proposal

Where a proposition is expected, a test says that it is true:

```heather
theorem ends(g: Graph<V>, { a, b: V }, h: g.edge(a, b)): a ∈ g.nodes ∧ b ∈ g.nodes
theorem all_iff(s: FinSet<A>, p: A → Bool): s.all(p) ↔ (∀ a ∈ s, p(a))
```

- It stands for `g.edge(a, b) = true`, the same term. So no proof changes, and `rw(h)`, `ground` and `sets` work as before.
- `if` reads a test this way already. In `if h: g.edge(a, b) { … }`, `h` is a proof of `g.edge(a, b) = true`.
- Goals and errors show it without `= true`.
- `&&`, `||` and `!` stay for tests. Where a proposition is expected they are refused, and the message says `∧`, `∨` or `¬`. Otherwise there would be two ways to say "both".

The other way is a proposition with a name of its own beside each test, `g.Edge(a, b)` beside `g.edge(a, b)`, as `SwissTable::Has` is now. That is a second name, a definition and a proof that the two
agree, for each test. And it can't help with `p(a)` in `all_iff`, since `p` is any function.

## What the library has

`= true` is there 1,970 times in 197 files of `lib/std` (without comments), and `= false` 739 times in 133 files. By what stands on the left:

| | `= true` | `= false` | What should happen |
|---|---|---|---|
| A test without a proposition: `s.has(a)`, `g.edge(a, b)`, `span_has(s, x)`, `is_nan(F, x)` | 755 in 129 files | 214 in 81 | The proposal. For sets, `a ∈ s` ([[finite-set-notation]]) |
| A test that the theorem gets, such as `p(a)` with `p: A → Bool` | 81 in 29 | 30 in 15 | The proposal. There is no other name that one could write |
| A proposition exists: `leb(a, b)`, `same(a, b)`, `both(a, b)`, `xs.all(p)` | 173 in 60 | 89 in 34 | Write it: `a <= b`, `a = b`, `∧`, `∀ a ∈ xs, …`. This changes the statement, so the proofs need a look |
| Inside the tactics, `lib/std/tactic`: a checker says yes to a certificate | 539 in 28 | 196 in 20 | Can stay. Here the `Bool` is the subject |
| About a `Bool` itself: `b = true`, `false = true` | 422 in 52 | 210 in 32 | Stays. It is an equation, and the proofs follow its two cases |

34 of them are in an `if`, as in `if left: s.has(a) = true { … }`. There `if left: s.has(a) { … }` gives the same fact today.

## What is there (2026-12-24)

The language has it. `crates/k1-cli/tests/claims.hthr` uses it in parameters, in fields, under `∀`, `∃`, `¬`, `∧` and `↔`, as an argument, and as what a function to `Sort` gives.

- `Elab::as_claim` in `crates/elab-v2-arena/src/condition.rs` puts in `= true` where the type of something that has to be a proposition is `Bool`. It only runs where there was an error before.
- Goals show `p(1)` for `p(1) = true`. For a variable, `b == true` stays. It is written out too where `p(1)` would mean the test, as in an equation between two propositions, and
  in an error that compares it with another kind of statement: "expected: `p(2) == false`, found: `p(1) == true`".
- `∧` and `∨` where a test is expected are refused with the name of the other sign as well.

## What is left

- The library: the statements in the first two rows of the table.
- `= false`, second and by hand. `¬g.edge(a, b)` is another statement than `g.edge(a, b) = false`, and `if` gives its second branch the latter. It should give `¬g.edge(a, b)`, and `ground` should
  take either. In `lib/std/finite` and `lib/std/graph`, the second branch wanted `¬` in 16 places and `= false` in 2. The 16 say `by ground(here)` where `here` would do,
  as in `rw(flow.step_out(x, a := a, by ground(here)))`, and `rw` then needs the names of the hidden arguments too.
- What stays: 41 or more theorems say that two tests are equal, as `g.next(a).has(b) = g.edge(a, b)`. With `↔` they would read better, but `rw` only takes equations.

It belongs to the rule in [[class-ops-prop-vs-bool]]: in a statement, a relation is a proposition.

## Done when

The two theorems above check as proposed, a goal shows them that way, and `lib/std/graph` has no `= true`.
