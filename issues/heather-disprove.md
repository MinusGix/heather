---
title: A counterexample when a claim is false
status: open
labels: [tooling, testing, design, lost-in-cutover]
area: tactics
created: 2026-08-05
updated: 2026-12-24
milestone: [tac-general]
---

The most expensive mistake is a long search for a proof of something false, and a statement in the middle of a proof is often slightly
wrong. A small example that breaks it ends that at once. When any tactic failed, the old checker tried small values for the unknowns: numbers,
words at their ends, `Option`, lists, enums, records. It printed values only after computing that every hypothesis holds and the goal is false.
Before that, `heather disprove` was the plan for the same search without a proof.

Today only the solvers for one kind of claim do this:

| Claim | Today |
|---|---|
| `a - b + b = a` on `Nat` | `omega: counterexample to a - b + b == a [a = 0, b = 1]` |
| `a <= a + b` on `u8` | an example, though in the words of the solver: `b.toNat() = 255, (a + b).toNat() = 0, a.toNat() = 1` |
| `append(xs, ys) = append(ys, xs)` | `ground: can't prove …`, no example. `[0]` and `[1]` would show it |
| `o = None` for `o: Option<Nat>` | ``ground: can't prove `o == None` `` |

`omega` can also name values that don't break the claim, because it treats a product or a function call as an unknown number
([[omega-div-mod-goal-cost]]).

## Wanted

1. **After a failed tactic**, try small values and show the first that breaks the claim, with both sides computed:
   `xs = [0], ys = [1]: the left side is [0, 1], the right side is [1, 0]`.
2. **For words**, say when the claim holds for numbers and fails only because a sum wrapped around, and name that sum.
3. **For a statement without a proof**: `by ?` or a command that only searches.
4. Every example is confirmed by computing it, hypotheses included. A type parameter is tried at `Nat`.
5. "No example among 500 tries" must never read like "true".
6. If `ground` stops with one case left, name the case. If two calls differ in one argument, say which equation would close it.

The old search is in `git show legacy-final-2026-12:crates/elab/src/counterexample.rs` (1,532 lines). Its main work was making values for a list
of parameters where a type depends on earlier values. The fast kernel can compute the sides. Errors as data: [[json-diagnostics]].

The text before the move to K1: `git show legacy-final-2026-12:issues/heather-disprove.md`.

## From merged issues

- [[tactics-differential-counterexample-diagnostics]]: For two memory ranges that should be apart, the example is an address that lies in both, with the start and length of each.
