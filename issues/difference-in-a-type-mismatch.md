---
title: Point out where two types differ, and why they should be equal
status: open
labels: [diagnostics, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

"expected" and "found" are printed in full, and the reader looks for the difference. That is easy for two short
types. The old checker helped in six ways that are gone, for the cases where it isn't easy:

- **Where they differ.** For

  ```
  expected: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 100] == [1]
     found: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 99] == [1]
  ```

  it added "which differs at `99` against `100`". In the state of a machine with 20 registers that is all one wants to know.
- **Where a type came from.** `pair(n, b)` with `fn pair<A>(a: A, b: A)` says that `Nat` is expected for `b`. It used to add that `A`
  was found to be `Nat` from an earlier argument.
- **A theorem in the way.** After `theorem two: Nat { 2 }`, the claim `two = 2` by `Refl()` is refused with the two sides `two` and `2`.
  Nothing says that a theorem never computes, and that `two` should be a `fn`.
- **What a call expected.** `map(λ x => x + 1, xs)` where a `List<Bool>` is wanted says "expected function", with the mark on the function.
  The old checker added the callee and the types of its parameters as far as they were known.
- **False, or only too costly.** If the check ran out of steps, it was tried once more with eight times as many, to see if the
  statement is false.
- **The part that the kernel refused**, when the elaborator missed a mistake. Today it is "K1 rejected declaration", with no place.

One thing is better now: if both sides print the same, the hidden arguments are shown.

The old code is `git show legacy-final-2026-12:crates/elab/src/mismatch_notes.rs` (747 lines) and `refusals.rs`. The new place is
`mismatch` and `unequal` in `crates/elab-v2-arena/src/tactics.rs`. The first three are small, and useful every day.

## Done when

The first three examples print the extra line, with tests in `crates/k1-cli/tests/diagnostics.rs`.
