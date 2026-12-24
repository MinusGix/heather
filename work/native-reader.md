---
title: Reading Heather functions into the compiler's language
reviewed: 2026-12-24
---
## Done when
Every function on words, buffers, and structs and choices of them is read, with each loop, call and test in the code once. A refusal names the expression and its place in the source.

## Evidence
- One rule covers loops, calls, matches and changes of a type: before something would run, look whether the same expression has run. Section 7 of the [design](../docs/native/compiler-design.md#7-reading-a-function) follows it through a program.
- [once.hthr](../lib/native/examples/once.hthr) and [choices.hthr](../lib/native/examples/choices.hthr) have theorems about how many loops, calls, tests and stores there are. `sum` has one loop, `sort` two.
- `sort` and `planned` compile. `sum` takes 0.68 ticks for a byte and took 1.43. gcc takes 0.60 to 0.64.
- A function can have 500 operations in a row, 500 `let`s, or 100 `if`s.
- An `Option` or another choice can be a parameter, a field, what a loop changes, or matched on twice.
- What stops reading in lib/std, by how often: `cargo run --release -p heather-k1-bench --example survey`, under `scripts/capped`. What is left there is nearly all for proofs.

## Remaining
- Tests like `i + 2 < len(xs)`: [[native-reader-sums-in-tests]]. `base64_lent` and `levenshtein` of the [race](../bench/README.md) need it, and the other 26 forms are read.
- `heather build` stops at about 100 operations, because the kernel runs the compiler for its proof, and that takes a million steps for each.
- An `if` with a `let` or two changes in it doubles the kernel's work: [[block-values-under-binders]].
- [[native-reader-dependent-arms]] waits for a program that needs it.

## Decision
None is open.

## Resume
Sums in tests. The way is to compare without adding: `i + 2 <= n` is `2 <= n && i <= n - 2`, for any number of terms on both sides, with one theorem.

## Handoff
- [read.rs](../crates/elab-v2-arena/src/tactics/read.rs) makes code and proof together. `read/view.rs` says what an expression is (`View`, and `Run` for what has to run), `choice.rs` holds choices as a number and fields, `terms.rs` keeps scopes as balanced trees, `native.rs` does whole functions, calls and recursion, and `blame.rs` next to it finds the place in the source.
- The theorems are in [read.hthr](../lib/native/read.hthr), one for each step. What maps to one operation is a theorem with `register`, in [forms.hthr](../lib/native/forms.hthr).
- To see the code of a function, print it with `crates/k1-bench/examples/print.rs`.
- The answer to the [operations on places](../docs/native/place-operations.md) is on that page: no objection, and `nowhere` is missing.
