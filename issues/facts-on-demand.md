---
title: One place that finds facts for proofs and for the compiler, and names the missing one
status: open
labels: [compiler, design, traits, tactics, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-11-01
updated: 2026-12-24
---

Writing a proof and optimizing code ask the same questions: is `i < n` here? Can this sum overflow? Are these two buffers apart? There should be one place that
answers, for both:

```
fn first_two(xs: List<u8>, n: u64, h: n.toNat() <= len(xs)) → u64 {
    if 1 < n { xs[0].as_u64() + xs[1].as_u64() } else { 0 }
}
```

Today `xs[1]` is allowed because `omega` runs in the source. The optimizer (`lib/native/optimize`) finds facts for itself: from tests on the way, from ranges, and from rules.
`heather build --report` says which fact would have helped. A fact *proved in the source* counts by itself, since the reader says each hypothesis in the code as `known` ([how](../docs/native/compiler-design.md#7-reading-a-function), at "What the source proves is said in the code"). What is missing is one search for both.

The previous toolchain had a first version: a request for a fact, with a list of ways to find it and a limit on the work, and a verified range analysis
as one of them.

## What should happen

Minus's wish: write `h: i < n := by …` and have what is known found. `docs/native/compiler-design.md` §9 ("Finding facts") has the order: what the context
says, analyses such as ranges, theorems that are marked for it, then `omega` and `bv_decide` with a limit.

- An answer is a proof, about exactly the function or the place that was asked about. It is kept as long as its context lasts, and so is "not found".
- "Not found" never stops the compiler. It skips the optimization and **says which fact was missing**.
- A library can add an analysis. Analyses can use each other's results, and one can be asked for by itself, outside the
  compiler.
- Both sides of a test are known where they matter. In the old compiler, with `let a := x < y; let b := y < z;` made before the branches, the arm where both failed knew
  only one of the two.
- *(Works in the new one: `Graph::tell` passes facts backwards.)*
- *(Not in the optimizer yet.)* Two facts give a third: `a <= b` and `b <= c` give `a <= c`.

## Done when

A range analysis and a user's own theorem both remove a test in an example, and a third example is reported with the missing fact, which, once proved in the source,
removes the test.

## Worth reusing

`docs/native/facts-on-demand-design.md`, `git show legacy-final-2026-12:lib/std/tactic/fact_request.hthr`, and `lib/lang/facts/` in the same tag.

The text before the move to K1: `git show legacy-final-2026-12:issues/facts-on-demand.md`.

## From merged issues

- [[proof-carrying-function-analysis]]: What callers need to know about a function (what it changes, how long its result may be used) can be published beside it with its proof. A proof written by hand counts the same, and an analysis that gives up doesn't mean that the claim is false. For ownership, `docs/language/ownership-k1-design.md` is the plan.
