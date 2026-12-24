---
title: Machine code for every operation that the compiler reads
status: open
labels: [native, x86, ir, proofs, lost-in-cutover]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-10-21
updated: 2026-12-24
---

Some operations can be written and read, and then there is no machine code for them:

```
fn ones(x: u32) → u32 { x.popcount() }
fn ones::native → Native(ones) { by read }
```

`Native::compile_native(ones::native)` has `ok = false`, without a word about why. The same holds for `clz` and `ctz`, for the table in `lib/native/examples/crc32.hthr`, and for
a function with more than six words of arguments (a list is two of them) or more than eight of results.

## What is missing, by who needs it

| | Needed by |
| --- | --- |
| tables of constants: bytes after the code and an address relative to the instruction | CRC-32, SHA-256, every lexer |
| arguments and results in the caller's frame | any larger function |
| counting bits, leading and trailing zeros, for old and new processors | searching with words, hash tables |
| the high half of a product | division by constants ([[function-ir-divide-rows-remaining]]), random numbers |
| add with carry, subtract with borrow | large numbers, elliptic curves |
| rotates and byte swaps ([[x86-narrow-and-rotate-forms]]) | hash functions |

The old compiler counted bits and zeros, and had 32-bit rotates, byte swaps and tables. The high half it used only inside a division by a constant.
Longer carry chains it didn't have.

The high half of a product can't be written in the source either. This isn't read, and takes 40 seconds to say that a limit was reached:

```
fn high(a, b: u64) → u64 { ((a.resize(128) * b.resize(128)) >> 64).resize(64) }
```

## What should happen

- Each row becomes an operation in `lib/native/op.hthr` with a form in `lib/native/forms.hthr`, or a part of the way down.
- `compile` says *what* it can't compile, with the operation and the place in the source, instead of `false`.
- [[x86-view-more-instructions]] owns the machine's side: what an instruction does to one thread.

## Done when

The examples that count bits, `crc32` and one function with eight arguments compile, and an operation without code is refused by name.

The text before the move to K1: `git show legacy-final-2026-12:issues/verified-lowering-instruction-coverage.md`.
