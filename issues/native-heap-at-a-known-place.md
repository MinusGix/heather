---
title: A program's heap is handed from routine to routine, though its address never changes
status: open
labels: [native,machine-code,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A program has its memory at a [fixed address](../docs/native/compiler-design.md#a-whole-program), and each routine that uses it
gets that address and the length as arguments, and gives them back. With `count` that is three of the six registers for arguments.

*Example:* `heap_push` in the [primes](../lib/native/examples/primes/on_heap.hthr) takes nine words, so one is on the stack:

```
mov  [rsp], rbx          the word to push
mov  rdi, r12            count
mov  rsi, r13            the list: start, length, room
mov  rdx, r14
mov  rcx, r15
mov  r8, …               the heap: address, length
mov  r9, …
call push
```

## What it could be

A buffer whose address and length are numbers of the program. Then `[heap + 8*i]` is `[0x10000000 + 8*i]`, one instruction without a
register for the heap, and nothing is handed on. The address fits, since a program and its memory begin below 2 GiB.

Tables of constants are close to this: area 0 has a known place, and code reaches it without an argument. The heap would be a second such area, but one that
changes. So `Entry` and `Arrived` have to say that the heap's area is where the program says, in place of saying it of two registers.

What it needs from the source: only one heap, which each routine gives back
([what blocks will need](../docs/native/compiler-design.md#what-blocks-will-need)). An object file for C has no such place, so there it stays an argument.

## Done when

`push` gets no word for the heap in a program, and a routine that reads an item needs no register for the heap's address.
