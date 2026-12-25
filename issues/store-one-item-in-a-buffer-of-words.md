---
title: Store one byte in a buffer of 64-bit words with one instruction
status: closed
labels: [native, compiler, perf]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

A block of `u8`, `u16` or `u32` lies packed in the 64-bit words of the memory ([how](../docs/native/push-to-memory.md#blocks-of-u8-u16-and-u32)). Reading an item is a load of its word and a shift. Writing one loads the word, clears the place, puts the item in and stores the word:

```heather
with_item(w, word, k, x) = (word & !(ones(w) << below(w, k))) | (x << below(w, k))
```

In a loop that fills a block of bytes (`through_8` in [`bytes_in_memory.hthr`](../lib/native/owning/examples/bytes_in_memory.hthr)) that is about 20 instructions and 1.6 ns for each byte. Each round also waits for the store before it, since eight bytes lie in one word. `mov byte ptr [r + i], x` does the same.

**What is needed:** an operation of the compiler's language that stores an item of width `w` at place `i` of a buffer of 64-bit words. Its value is `replace(ws, i / per(w), with_item(w, word, i % per(w), x))`, and the instruction is one store. Then `item_write` in [`items.hthr`](../lib/native/owning/items.hthr) uses it, and nothing about blocks has to be proved again. The proposal in the [compiler's page](../docs/native/compiler-design.md) (a part of a buffer, seen as words of another width) would give this too, and also a load of one byte and loops over the bytes with vector registers, which [grep](grep-in-heather.md) wants.

**Done when** the loop in `through_8` has one store and no load for each byte.

## Log

- 2026-12-25: `store_item(w)` and `load_item(w)` are operations now, and `peek` and `poke` have a width. `item_places.hthr` registers for both memories that `item_write` is one of them. The loop in `through_8` has one store and no load for each byte: 12 instructions and not 29, and 1.04 ns and not 1.95. `write_a_byte` in `lib/native/examples/optimized.hthr` keeps it so. A packed block as a buffer of bytes, for loops with vector registers, is still to do ([design](../docs/native/compiler-design.md#items-of-1-2-and-4-bytes-in-words)).
