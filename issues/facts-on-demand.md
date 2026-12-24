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

## What the reader hands to the optimizer

Decided on 24 December 2026 (question 301): a hypothesis counts by itself. `fn low(x: u64, h: x < 256) → u64 { x & 255 }` is just `x`. This is the reader's part. The optimizer needs nothing new, since it has `Op::known`: an operation on a bit, whose condition is that the bit is `true`, and which is no code.

- **For each hypothesis `h: P` in scope where `P` can be decided on words, bits and lengths,** the reader writes the code of the test `P` and then `known` on its bit, with the proof from `h`. That is what `if Native::proved(h) { … }` gives today through `Form::proved` in [forms.hthr](../lib/native/forms.hthr), without the `if`.
- **Where:** at the start of the function for its parameters, at the start of a round for what a loop's invariant says, and after a `let` or a call for what that proves. As early as its variables are there, since the optimizer knows a fact from there on and not before.
- **Which:** `<`, `<=`, `==` and `≠` on words, the same on `x.toNat()` and `len(xs)` where both sides are below 2⁶⁴, bits, and `∧` of such. A `Nat` in it that no word holds, such as `n` in `Buffer(u32, n)`, can't be computed: leave the hypothesis out. The same for quantifiers.
- **It costs nothing in the end:** a test that only `known` uses goes away in the last step (`thinned(false, …)`). It costs steps of the kernel, so a hypothesis that mentions no value of the code should be left out.
- **To try it:** `low` above has no `&` left. In `lib/native/examples/proved.hthr` each `if proved(h)` can go, and its counts in `optimized.hthr` stay. `heather build --report=low` shows the step, and without the hypothesis the missing fact.

## Done when

A range analysis and a user's own theorem both remove a test in an example, and a third example is reported with the missing fact, which, once proved in the source,
removes the test.

## Worth reusing

`docs/native/facts-on-demand-design.md`, `git show legacy-final-2026-12:lib/std/tactic/fact_request.hthr`, and `lib/lang/facts/` in the same tag.

The text before the move to K1: `git show legacy-final-2026-12:issues/facts-on-demand.md`.

## From merged issues

- [[proof-carrying-function-analysis]]: What callers need to know about a function (what it changes, how long its result may be used) can be published beside it with its proof. A proof written by hand counts the same, and an analysis that gives up doesn't mean that the claim is false. For ownership, `docs/language/ownership-k1-design.md` is the plan.
