---
title: The library's routines are proved again in every program
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

A program that reads numbers and keeps them in memory from Linux has 41 routines, and about 35 of them are the library's: writing a text, a block of the heap, the digits of a number. The proof has a theorem for each, that the compiler makes these bytes (`made_0` to `made_40`). For the library's routines the compiler does the same work in every program.

**What it costs.** These theorems take 33 seconds of CPU of a build that takes 30 seconds on 4 cores, and 10 of those by the clock. The kernel's answers about bytes are kept between builds, and its proofs aren't. Measured on 429b30049, in million steps:

| Routine | Improved, planned and selected | The bytes at their places | Together |
| --- | --: | --: | --: |
| `made_3` | 35 | 19 | 54 |
| `made_5` | 28 | 18 | 46 |
| `made_15` | 32 | 15 | 47 |
| `made_40`, which is the program's own | 57 | 26 | 83 |

**The idea:** a theorem in the library for the first column. It says which lines the compiler makes of a routine. A program's proof uses it, and works out only the bytes.

**What is in the way.** `Native::made` in [placed.hthr](../lib/native/object/placed.hthr) gives the compiler functions that are about the whole program: `o.conv` and `o.sums` say of *every* routine how it is called and what it changes. So the term is another one in each program, though the compiler only asks about the routines that this one calls.

**A way that needs no theorem about the whole compiler:** let those functions come from a short list, the routines that `x` calls with their facts. In a program that list is worked out from the contents of the file, which is cheap, and then it is the same list as in the library's theorem. Three things are left to show:

1. For a routine that isn't in the list the function says the usual convention, and that it may change anything. That is weaker than what the program knows, so it holds too.
2. The tables: the list has those that this routine uses, and where each is in the file is a matter of the bytes.
3. The tiny routines that are placed in it (`tiny` of the program) come from the same list.

**What it would bring:** about two thirds of the time for the library's routines. With many cores nothing by the clock, since the program's own `main` takes longest there. So it is for the tests and for small machines, and it isn't urgent.

Related: [[start-with-a-page-is-one-large-proof]], [[proof-loads-what-it-mentions]].
