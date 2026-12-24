---
title: Choose how a type is stored, apart from what it means
status: open
labels: [compiler, design, runtime, lost-in-cutover]
area: heather-in-heather
milestone: [nc-numbers, nc-ownership]
created: 2026-07-24
updated: 2026-12-24
---

What a proof talks about and what runs are two things. `Nat` is counted by ones in
proofs, and should be machine words when it runs. A set may be a sorted array. A list of
lines may be cells in one large block. One wants to say once how a type is
stored, prove it once, and then compile functions that only mention the type.

The old toolchain had a declaration `datarepr N for T { … }`, and made the stored version of
simple functions from it. Today a declaration of this kind doesn't exist, and `by read`
knows a fixed list of stored types: words, lists of words, and records of them.
[Section 6 of the compiler's design](../docs/native/compiler-design.md) wants
representations that users add.

## What is settled (Minus, 2026-08-14 and 15)

- A representation is a type `R`, a function `abs: R → T` that says what a stored value means,
  and `inv: R → Sort` for which stored values are good. It isn't an isomorphism: several
  stored values may mean the same, and some values of `T` may have none.
- Where a condition depends on the input (an index in range), it is a precondition. Where it depends
  on the machine (no room left), it is an outcome that the caller sees.
- Nothing is converted silently between two representations.
- Every inductive type has a plain representation that always works.
- One function uses one representation for each type unless one says otherwise. That is a
  default and not a limit, since a conversion has two.

- A `Vec` is a library type made of an owned block, as in Rust, and the compiler doesn't know it (Minus, 2026-12-24: "This does sound better, yeah. Some abstraction over raw pointers is fine."). How types are kept, step by step down to bytes, is in [the design](../docs/native/representations-design.md#wider-from-the-type-down-to-the-hardware).

## What to build

- One representation for a whole family: `SInt(n)` at any `n`, not one for each width.
- Constructors with a condition. Adding to a list in an arena needs room.
- A list of any type that can be written as bytes, and a binary tree with two links in a node.
- Functions by recursion come over: a function that *returns* a part of what it takes apart
  (`fn pred(n: Nat) → Nat`, the tail of a list) needs the part in its stored form. The way is
  to store it again and use that this gives back what was there.

## Lists and trees without pointers

Minus, 2026-12-24: a simple inductive type like `List` should become an efficient flat array, and a syntax tree that has a box in each node in Rust could be kept in a flat form that is much faster. "Something to file for later."

- **`List<A>` stays the list of mathematics,** and compiled code keeps it as an address and a length. That is so today for lists of words. A list of nodes with pointers is a type of its own, `LinkedList<A>`, for programs that hang one list on another or insert in the middle.
- **A tree** can be one block with its nodes behind each other. `Add(Lit(1), Lit(2))` is then

```text
0: Add   right = 2        the left child is always the next node
1: Lit 1
2: Lit 2
```

  Going through the whole tree in order follows no pointer at all, and all of it is given back at once. The price: a subtree can't be replaced in place by a larger one. So a program that rewrites trees needs the other form, or builds a new block.
- As with every representation, a proof speaks of the inductive type and doesn't see the difference.

## Done when

`Set` has a second representation as a sorted array, defined in a user's file. A loop
that uses only the operations of `Set` compiles with it and has the usual theorem.

## What it assumes from elsewhere

- **[[layout-first-order-description]]** owns fields side by side.
- **[[runtime-nat-checked-arithmetic]]** owns `Nat` as words.

Longer texts: `docs/native/datarepr-design.md` (of the old toolchain, and partly given up on
2026-12-06) and `docs/native/storage-representation-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/datarepr-separation.md`.
