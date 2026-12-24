---
title: Name the declarations that the small kernel cannot finish
status: closed
labels: [kernel, testing, trust]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

`heather replay` with the small kernel is the second opinion on the library. For mathematics, category theory and
`lib/k1` the test wants every declaration checked. For the rest of `std` it doesn't
(`the_rest_of_std_in_the_small_kernel` in `crates/k1-cli/tests/library.rs`):

```rust
check("std", &["std"], &done, 5_000_000, 187)   // 187 declarations may stay unfinished
```

It says how many, and not which. If one proof gets faster and another one stops finishing, the number stays the same and the
test is green. And nobody can say which theorems of `std` rest on the fast kernel alone.

`5_000_000` is a twentieth of the steps that the other packages get. A comment there says that some of the 187 would finish with
more. Before 2026-12-23 separate tests replayed words, SHA-2 and Linux with the full number, but each stopped at the
first declaration that took too long.

## Wanted

- A list of the names that may stay unfinished, in a file beside the test, with the reason where it is known
  ([[bv-decide-small-kernel-replay]], [[small-kernel-repeats-shared-terms]]).
- The test fails for a new name, and also when a listed one finishes, so that the list only shrinks.
- One run with the full number of steps, to put on the list only what needs it.

## Done when

The number is gone from the test, and `docs/trust-base.md` points to the list.

## Log

- 2026-12-24: The names are in [crates/k1-cli/tests/unfinished](../crates/k1-cli/tests/unfinished/README.md), one on each line, with a reason for each area. The test names each proof that isn't there. `UNFINISHED=write` writes the lists again.

  Two things are different from what is wanted above:

  - A listed proof that finishes is no failure, and only said if there are many. Otherwise two branches that both change the library can't be merged without measuring the sum, which was the trouble with the number.
  - The lists have what takes over 4 million steps, and the test allows 5 million (`cost`: 16 and 20). 43 proofs of `std` are in between, and would come and go with small changes.

  Nobody has made the run with the full 100 million steps for all of them. The reasons for `std::parse`, `std::sys` and most of `std::tactic` aren't known, and the list says so.
