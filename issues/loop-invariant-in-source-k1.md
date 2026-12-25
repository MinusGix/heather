---
title: A `while` loop can't say what stays true in every round
status: closed
labels: [elaborator, proofs, native, lost-in-cutover, ask-minus]
area: language
created: 2026-12-22
updated: 2026-12-25
milestone: [lang-sequencing]
---

In the body of a loop, `omega` knows the test, and nothing that was true before the loop about a variable that changes. So these are
refused, with a counterexample from a round that can't happen:

```heather
fn f(xs: List<u8>, n: u64, h: n.toNat() <= len(xs)) → u8 {
    let mut i = 0; let mut t = 0;
    while i != n { t := t + xs[i]; i := i + 1; }      // needs i <= n
    t
}
```

Binary search is the more important one. With `while lo < hi` the place `(lo + hi) / 2` is in range only if `hi <= n` stays true.

Two ways around it work today. Repeat the fact in the test (`while lo < hi && hi <= n`), which costs a comparison in each round.
Or keep the fact with the value, as `Buffer(A, n)` does for the length of a list.

A form such as `while lo < hi keeps hi <= n { … }` would put the proof in the state. The body then has the fact, and `omega` proves it
at the start and for the next round. The state's proof isn't there at run time, and the reader leaves out proofs already. It needs the four things that
[section 4 of the elaborator design](../docs/elaborator/small-elaborator-design.md#4-what-a-new-surface-form-must-bring) asks for.

## Done when

Binary search over a sorted `List<u32>` is written with one comparison in its test, checks, and is read by `by read`.

## From merged issues

- [[span-caller-of-fact-taking-loop]]: A sort is the case to test: its outer loop calls an inner loop that needs `j <= i` and `i < len(xs)`.
- [[spec-auto-ir-and-loop-ranks]]: A loop that doubles: `let mut i: u64 = 1; while i < cap && i < 1000000 { i := i + i; }` is refused with "nothing shows that this loop ends", because nothing says that `0 < i` stays true. Then no counter is needed that only shows the end.

## Log

- 2026-12-24: Binary search with a loop, tried for `lib/std/cost/binary_search.hthr`:

  ```heather
  fn find(xs: List<ℕ>, k: ℕ) → ℕ {
      let mut lo = 0; let mut hi = len(xs);
      while lo < hi { let m = (lo + hi) / 2; if xs[m] < k { lo := m + 1; } else { hi := m; } }
      lo
  }
  ```

  "nothing here shows that this position is in range: counterexample to (lo + hi) / 2 < len(xs) [len(xs) = 0, hi = 1, …]". The file uses a recursive function that takes the proof `low + size <= len(xs)`.

  A list that the loop writes to has the same gap, since its length stays the same in each round and nothing says so:

  ```heather
  fn copy(old, new: List<ℕ>, h: len(old) <= len(new)) → List<ℕ> { let mut new := new; for i in len(old) { new[i] := 1; } new }
  ```

  "counterexample to i < len(new)". With `new: Buffer(ℕ, room)` it checks.
- 2026-12-24: `while … invariant …` was parsed, and nothing read it. It is an error now, which points to `Loop::repeat_rule`.
- 2026-12-24: The union-find of [Kruskal's algorithm](../bench/programs/kruskal/kruskal.hthr) has two such facts. Every parent is below `n`, and no walk to the root goes in a circle. The program tests the first in each
  round and has a counter for the second. With a struct that holds the buffer and the proof both go, for about 40 lines more.

  What is true when a loop ends isn't known after it either, not even its own test:

  ```heather
  fn after(n: u64) → u64 {
      let mut i: u64 := 0;
      while i < n { i := i + 1; }
      have done: n.toNat() <= i.toNat() := by omega;      // counterexample
      i
  }
  ```
- 2026-12-24: [Question 429](../docs/tactics/proofs-that-follow-the-program-design.md#10-questions) asked for the small form, a claim without a name that `omega` proves. Minus would rather have such claims found.
  [A trial](../docs/tactics/proofs-that-follow-the-program-design.md#11-what-a-loop-keeps-found-by-heather-a-trial) says that this covers what we have: 18 of the 21 tests that are only there for a proof, and the other 3 if the function asks for what it needs. It costs nothing where `omega` needs nothing more. Nothing is built.
  [plain_search.hthr](../examples/loops-sketch/plain_search.hthr) is the first program for it.
  What is known at the end of a loop with `&&` helps now, since `omega` reads `¬(P ∧ Q)`.
- 2026-12-25: Done without a word: [[what-a-loop-keeps-is-found]]. All programs above check as they are written, the one that doubles too, but for the last. A
  `List` that the loop writes to still needs `Buffer`, since only numbers are compared. Two counters that go up together (`base64`) would need the word.
