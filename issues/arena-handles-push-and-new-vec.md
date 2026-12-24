---
title: Growable buffers, a growing hash table and an arena in compiled code
status: open
labels: [ownership, native, library, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-11-24
updated: 2026-12-24
---

A program that collects lines, or builds a table while it reads, doesn't know how much
room it will need. It wants a buffer that grows. There is none: the library's `Buffer`
has a fixed room, `by read` refuses `append(xs, [1])` ("this takes a buffer or word
apart one piece at a time"), and compiled code can't get memory at all.

```heather
fn push(v: &mut Vec<u8>, x: u8) {
    if v.len == v.room { v := grow(v); }
    v[v.len] := x;
    v.len := v.len + 1;
}
```

## What should happen

[The design for ownership](../docs/language/ownership-k1-design.md) has the plan (§2, "A buffer that
grows", and §7). Its sketch proves a loop that grows its buffer.

- `Vec<A>` *means* a list, and is stored as a pointer, a length and how much room there is.
- The old block can't be used after `grow`. A block is freed after its last use.
- **No room** is something one can see. `v.push(x)` may stop the run, and the theorem about
  the program says so. `v.try_push(x)` lets the program decide. Which one is usual is the design's question 42.
- Memory comes from a routine that asks Linux for it (`mmap`), and its refusal is the "no room" case.
- **A hash table that grows** is built on it. Every lookup gives the same before and after
  the move. A table with open addressing keeps one slot empty, or a search may not end.
- **An arena** is a library type: many small lists in one block, freed together. A handle into
  it is a number. If a handle may outlive the arena's contents, a count in the handle and in the
  block says so with one comparison, or a proof says that it can't.

`sort` and `tac` on the lines of a file are the test, since both must hold all lines at once.

## Done when

A hash table that grows compiles, with the theorem "the right answer, or no room", and
`sort` runs on a file that is larger than its first block.

## What it assumes from elsewhere

- **[[ownership-checker]]** owns the check, and **[[compiled-data-structures]]** the other structures.
- **[[static-linux-programs]]** owns programs that run.

The old arena had fixed room and stopped with exit status 139 when it was full:
`git show legacy-final-2026-12:lib/native/runtime/arena.hthr`, with its laws in `arena_laws.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/arena-handles-push-and-new-vec.md`.

## From merged issues

- [[native-arena-mmap]]: The call is `mmap(NULL, size, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`, and `ENOMEM` is its refusal.
- [[runtime-hash-map-rehash]]: The size of the table should be a variable and not 4. Then the distance between two slots, `(b + cap - a) % cap`, needs lemmas over `%` that `omega` doesn't find.
