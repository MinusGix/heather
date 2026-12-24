---
title: Prove by itself that a function respects ≈
status: open
labels: [kernel, metaprogramming, design, lost-in-cutover]
area: tactics
created: 2026-07-23
updated: 2026-12-24
milestone: [tac-general]
---

Two reals can be `≈` without being equal, so each function on them needs a theorem that it respects `≈`. The library has
over a hundred of these theorems, written by hand, and each new function needs one more before `rw` can go under it. The old checker derived them:
`rel_cong(h)` proved one in place and `rel_derive f` made a theorem that could be used again.

Tried on 2026-12-24 (`K: CommRing`, `h: a ≈ b`):

| Claim | Today |
|---|---|
| `poly(a) ≈ poly(b)` for `poly(x) := x * x + x + 1` | `rw(h)`: "no theorem says that this respects `≈`". `ring(h)` works, for polynomials only |
| `twice(f, a) ≈ twice(f, b)` for `twice(f, x) := f(f(x))`, with `f` respecting `≈` as a fact | the same message |
| `pick(c, a, y) ≈ pick(c, b, y)` for `if c { x * x } else { y }` | the same, also in the arm `match c { true => … }` |
| `total(f, xs) ≈ total(g, xs)` for a sum over a list, from `∀ x, f(x) ≈ g(x)` | proof by hand along the list; in the arm `rw` finds no `f(x)`, since the goal still says `total(f, Cons(x, r))` |

## Wanted

- **`rw` looks inside a definition** when no theorem is registered for it, as long as it isn't recursive. That covers the first three.
- **`generate respects(f);`** proves the theorem for `f`, gives it a name and registers it: for a body of calls, `if`, `match` on data that is
  the same on both sides, and recursion along a list or a tree.
- A theorem that is registered is used, and the body isn't opened. So a large function costs nothing at each use.
- When a step has no proof, the message names that step in the function's own words ("`if x < 0`: the test may differ for `a` and `b`") and says
  what would be enough. It doesn't say that the claim is false.
- The two inputs may take different branches if the results are `≈` anyway. For that the user proves the mixed cases.
- `h` and the result may use different relations: a list as a set goes in, its length comes out by `=`.
- Other relations than `≈` by the same way, such as "same up to silent steps" for programs ([[eutt-tactics]]).

`Respectful(R, S)(f, g)` and its rules are in `lib/std/core/relation/props.hthr`, and [[relational-transfer-core]] has the theory.
Written in Heather, this is a generator ([[generators-in-the-language]]). In Rust it is a new case of `rw`.

The text before the move to K1: `git show legacy-final-2026-12:issues/setoid-auto-lifting.md`.

## From merged issues

- [[relational-cross-branch-proofs]]: Try the cheap rule first (both take the same branch), and leave out pairs of branches that can't happen.
- [[relational-ordinary-branches]]: A test may depend on the input if it gives the same answer for `≈` inputs. That is a theorem of its own, and the user can supply it.
- [[relational-recursive-derivation]]: A tree with two recursive calls is the test beside the list. Watch out for lists used as sets: that two lists agree place by place says less than that they have the same members.
- [[relational-higher-order-derivation]]: Example of a chain: a set, listed without repeats (up to order), and its length (by `=`). The relation in the middle has to be chosen by the user, since the type `List` alone doesn't say it.
- [[relational-derivation-diagnostics]]: Tell apart: no proof found, two proofs fit, something that isn't supported, and out of steps.
- [[relational-derivation-cost]]: In the old checker the finite sets were the slow case: a class with many fields was opened again at each step. Register a theorem at each named function so that bodies are opened once.
- [[respects-for-relations-on-states]]: The same for relations between states, also inductive ones. Its example has 290 lines that such a generator would write.
