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
- In the [race](../bench/results/README.md), all 24 programs compile, and it was 14 of 23. In the middle they take 1.3 times as long as with `gcc -O2`, and it was 4 times. That is with the optimizer.
- A test like `i + 2 < len(xs)` or `2 * i + 1 < len(xs)` is read for any sum on either side, with constant factors, and nothing in it can wrap. The code for it has no branch, so the optimizer can make a jump of each part, and move what doesn't change out of a loop: [sums.hthr](../lib/native/sums.hthr), with one theorem. [Heapsort](../bench/programs/heapsort/heapsort.hthr) uses it.
- A place can be a sum or a product, as in `xs[i + 1]` and `xs[i * width + j]`. It costs no test: a place is less than 2^64 because the buffer is.
- A function can have 500 operations in a row, 500 `let`s, or 100 `if`s.
- `foldr(xs, op, s)` is read as a loop if `op` may be grouped and ordered as one likes: [totals.hthr](../lib/native/totals.hthr). The laws are an instance, and a refusal says which one is missing.
- An `Option` or another choice can be a parameter, a field, what a loop changes, or matched on twice.
- What stops reading in lib/std, by how often: `cargo run --release -p heather-k1-bench --example survey`, under `scripts/capped`. What is left there is nearly all for proofs.

- With `import native::vectors;` a plain `for` loop does several places in a round, in the vector registers: totals, and buffers that are written place by place. [plain_loops.hthr](../lib/native/examples/plain_loops.hthr) has theorems about which ones, and `heather build --report` says why another one stays as it is.
  A loop where no instruction does a step for all lanes stays plain, such as `total + x / 3`.
- A hypothesis counts by itself: whatever is proved in scope and can be tested is known to the optimizer.
- `Slots<u64, n>` is a block of memory: `Slots::new`, `s[i] := x` and `s.get(i, h)` are one operation each. What only reads a block comes before what changes it, wherever it is in the source. [own_blocks.hthr](../lib/native/examples/own_blocks.hthr) has theorems about how many blocks there are, and [own_vector.hthr](../lib/native/examples/own_vector.hthr) is a vector that grows.

## Remaining
- Loops with lanes that count with a word, and those that add up wider words: [[native-plain-loops-in-lanes]].
- `RoomVec`, the vector of the library. `v[i]` is read, and `push` isn't: [[native-reads-the-library-vector]] has the three things that are missing. One of them is a clause in what `Native(f)` says.
- `heather build` refuses a function with a block, since what it makes has no heap yet. The theorem for that is there: [one theorem for a whole program](../docs/native/push-to-memory.md).
- An old block that is read with a proof from one arm only, after the block was changed. The reader refuses that, and the source has to read it first.
- Tests with a product of two words, `i * width + j < n`: [[native-reader-product-of-two-words]]. That needs the upper half of a multiplication as an operation.
- `heather build` stops at about 100 operations, because the kernel runs the compiler for its proof, and that takes a million steps for each.
- [[native-reader-dependent-arms]] waits for a program that needs it.

## Decision
None is open.

## Resume
[[native-plain-loops-in-lanes]], first `resize` on lanes, together with the instructions. The [second answer on that page](../docs/native/vectors-in-the-source.md#who-has-to-look-at-what) has a table of what works.

## Handoff
- [read.rs](../crates/elab-v2-arena/src/tactics/read.rs) makes code and proof together. `read/view.rs` says what an expression is (`View`, and `Run` for what has to run), `choice.rs` holds choices as a number and fields, `terms.rs` keeps scopes as balanced trees, `native.rs` does whole functions, calls and recursion, and `blame.rs` next to it finds the place in the source.
- The theorems are in [read.hthr](../lib/native/read.hthr), one for each step. What maps to one operation is a theorem with `register`, in [forms.hthr](../lib/native/forms.hthr).
- To see the code of a function, print it with `crates/k1-bench/examples/print.rs`.
- The answer to the [operations on places](../docs/native/place-operations.md) is on that page: no objection, and `nowhere` is missing.
