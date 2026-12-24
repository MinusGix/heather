---
title: Two types are called `Buffer`
status: open
labels: [library,memory]
area: mathematics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

| | Its value | `n` is |
| --- | --- | --- |
| `Buffer(A, n)` in [lib/std/data/list/buffer.hthr](../lib/std/data/list/buffer.hthr) | a list with **at least** `n` items | how far one may write, as in `to[i]` with `i < n` |
| `Buffer<A>(n)` in [lib/std/memory/buffer.hthr](../lib/std/memory/buffer.hthr) | a list with **at most** `n` items | the room that it has |

The first is for a program that is lent memory by its caller. The second holds its own memory. It is the one of the [memory design](../docs/native/memory-design.md#7-what-new-memory-holds), which Minus agreed to (question 116).

A file that imports both gets an error where it says `Buffer`.

## Done when

One of them has another name. The coordinating session agreed on 2026-12-24 that the first is renamed, as one small commit, at a moment when no other branch has changes in these files. The proposal is `AtLeast(A, n)`, since what it says is that a list is long enough, in `lib/std/data/list/at_least.hthr`.

## What the rename touches

The compiler, the reader and the tactics don't know the name. These files do:

| Where | Files |
| --- | --- |
| The type | `lib/std/data/list/buffer.hthr` |
| Library | `lib/std/cost/growing_vector.hthr` |
| Examples of the compiler | `buffers.hthr`, `sort.hthr` and `guards.hthr` (only its import) in `lib/native/examples` |
| Tests | `crates/k1-cli/tests/objects.rs`, `crates/k1-cli/tests/words.hthr` |
| Sketches | `owning.hthr` and `ran_out.hthr` in `examples/compiler-sketch` |
| Comparison with C and Rust | 13 programs in `bench/programs`: `add_big`, `base64`, `bubble_pass`, `copy_bytes`, `insertion_sort`, `levenshtein`, `matmul`, `merge`, `prefix_sums`, `quicksort`, `reverse`, `sha256_block`, `sieve`. Their pages in `bench/results` quote them |
| Documents | one line in `docs/proof-guide.md`, one in `lib/std/memory/README.md` |

On 2026-12-24 these branches had open changes to the files above, or new files with the name:

| Branch | Changed | New files with the name |
| --- | --- | --- |
| `claude/next`, `claude/machine-code` | `levenshtein.hthr`, `objects.rs`, the proof guide | `loops.hthr` and `missing.hthr` in `lib/native/examples`, `edit_row.hthr` and `edit_row_is.hthr` in `lib/std/text` |
| `claude/optimizer` | `objects.rs`, the proof guide | `loops.hthr`, `missing.hthr`, `proved.hthr` |
| `claude/object-files`, `claude/real-functions` | `objects.rs`, the proof guide | `loops.hthr`, `missing.hthr` |
| `claude/reader` | `objects.rs` | `choices.hthr`, `once.hthr`, `sums.hthr` |

So the moment is after these are merged.
