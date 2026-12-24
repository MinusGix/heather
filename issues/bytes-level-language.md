---
title: Compile code that works with addresses, such as a tree in a buffer
status: open
labels: [native, function-ir, memory, ownership, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-11-25
updated: 2026-12-24
---

Most programs never mention an address. Some have to: an allocator, a value whose low bit says whether it is a number or a pointer, a short string kept in the
word itself, a linked list.

```
inductive Tree { Leaf, Node(left: Tree, key: u64, right: Tree) }
fn left_most(t: Tree, start: u64) → u64 {
    match t { Leaf => start, Node(l, k, _) => left_most(l, k) }
}
```

Today only words, lists of words, and records of them can be stored. A tree can't be, and a user can't add a way to store it. The previous toolchain had a small
language with words and references in which such code was written and proved (`bytes_level`), and compiled arenas and linked cells with it.

## What should happen

`docs/native/compiler-design.md` §6 ("Code that cares about addresses", agreed in outline): the *same* intermediate language, in which one value is `memory` and an address is a
word. A representation says what it means that some words and some memory stand for a `Tree`, gives code for each operation, and proves it.
[[datarepr-separation]] owns how a user declares one. This issue owns the language below it.

## What the old one taught

- **A result must not depend on where the allocator put a block.** Proved there once: renaming the blocks before or after a run gives the same answer. Comparing two addresses of
  different blocks, or turning an address into a number that is returned, breaks it.
- **A store must not cut a stored reference in half.** Eight bytes that hold a reference are either replaced as a whole or left alone. Copying a range copies the
  references in it.
- **Fresh memory has no known content.** A read of it is an error to be excluded by a proof, and not zero.
- **Two windows of one block** may go to one function when they are apart. That is a fact like any other ([[facts-on-demand]]).
- Most proofs about registers, frames and branches never mention memory. Written that way, they served both languages.

## Done when

`left_most` compiles with a representation of `Tree` as cells in one buffer, written in a user's file, and a pointer with a tag in its low bit is read back
correctly by a theorem.

## Worth reusing

`git show legacy-final-2026-12:lib/native/bytes_level/bytes_level.hthr`, `bytes_level_renames.hthr` beside it, and `docs/language/ownership-design.md` §17.

The text before the move to K1: `git show legacy-final-2026-12:issues/bytes-level-language.md`.
