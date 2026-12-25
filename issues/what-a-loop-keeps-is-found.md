---
title: What a loop keeps is found, where a proof needs it
status: open
labels: [elaborator, ergonomics, proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Question 429 was whether a loop may say `while lo < hi keeps hi <= len(xs)`. Minus, 2026-12-24: "I feel like 99% of the time that should just be inferred if relevant or solved for via omega?"

```heather
let mut lo := 0;
let mut hi := len(xs);
while lo < hi && hi <= len(xs) {      // the second half is only there for `xs[m]`
```

**When `omega` can't prove something in the body,** and only then, guess simple claims from the text: each variable against its value at the start, and against what it is compared with. Keep those that are true at the start and that each round keeps, which `omega` answers. Throw out the others until nothing changes. Here `hi <= len(xs)` is left, since `m < hi`.

What was found is shown by the editor and by `?goal`. A word in the head of the loop is the fallback, for what can't be found.

## How it could be built

Read in the code on 2026-12-24, and not begun. [The trial](../docs/tactics/proofs-that-follow-the-program-design.md#11-what-a-loop-keeps-found-by-heather-a-trial) says which guesses are worth making.

1. **When.** `library_loop` in `crates/elab-v2-arena/src/loops.rs` reads the body with `round`. If an `omega` in it ends with a counterexample or "unproved", and only then, the loop is read again with guesses. "An import isn't loaded yet" and "needs a synchronized kernel context" are no reason: they come 131 times in `lib/std` and `lib/native`, and a counterexample never.
2. **A round can only be judged after the body was read,** and the body can't be read without the claim. So: throw out what fails at the start, *assume* the rest while the body is read, and then ask `omega` for each whether the new state keeps it. Throw out what fails, and read the body again with the others, until nothing goes. An assumed claim that is thrown out may have been needed, so the last pass counts, and no other.
3. **What is kept in the end** is only what an `omega` in the body used, and what that needs to be kept itself. The proof terms say which.
4. **Loops inside loops.** The inner loop tries first. If nothing helps there, its error goes to the outer one, which tries its own variables. In the worst case an inner body is read once per pass of each, so nine times for two loops.
5. **The state.** `pack_named` makes a plain pair with names, and a claim is about several variables, so it can't be one more part of that pair. It has to be a record around the state, `{ now, kept }`. By hand this works: with `struct Ends(n) { lo: u64, hi: u64, kept: hi <= n }` as the only variable, `lower_bound` checks with the test `lo < hi`, and so does `partition` with `i <= j ∧ j < hi`, and `by read` takes both.
   `Loop::Kind` needs an instance for such a loop, so that `λ now => …` still gets `now.lo`, and `?round` and `?end` get the claim as a fact.
6. **After the loop** the last state has the proof, so the 11 `if`s that always pass can go. An `omega` that fails *after* a loop has to lead back to it, which is one more way in than 1.

The order I would take: 1, 2 and 5 for one loop with the plain binary search, then 4, then 6. If 5 can't keep `now.lo` as it is in the proofs that exist, that is the point to stop and ask.

## Done when

The binary search above is written without `&& hi <= len(xs)`, and a count over `lib/`, `bench/` and `examples/` says how many such tests went away.
