---
title: The proof about a whole program is one proof, and three routines of the heap are too much for it
status: closed
labels: [native,performance,cli]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

`heather build` proves for a program that `whole.passes(file) = true`, and the kernel runs the compiler over all of its routines
for that ([`Standalone`](../docs/native/compiler-design.md#a-whole-program)). One proof may take 100 million steps. A program with a
[growing list on the heap](../docs/native/program-memory.md) has 13 routines and needs 218 million. (It was 242 million when the parts below were measured. The compiler has got better since then.)

| Compiled alone | Million steps |
| --- | --- |
| `Pages::take` | 65 |
| `Pages::give` | 41 |
| `Pages::new` | 34 |
| one digit to the output | 13 |
| a loop over the list | 7 |

With the limit at 2 billion, everything passes in 10 s. So the time isn't the problem yet.

**Where the steps are.** The same program takes 192 million without rules for the optimizer, and 176 million if `compile` gets the
parts as they are. So three quarters is choosing registers and making bytes, which happens for each routine by itself.

**What didn't help.** `take` and `give` have a large piece in common (`mark`, 50 million). As a routine of its own it is
compiled once. The four together still take 149 million, since they take the number of pages as an argument then.

## What was done

Object files had it already: each routine has a theorem that the compiler makes its bytes, if the others are where the list says. Now a
program for Linux goes the same way (`pieces_compile` in `lib/native/object/program.hthr`). `Standalone` only asks for `Compiles(code,
parts)`, and no longer who made the code. The theorem about a whole program (`main_works`) needed one thing of the compiler, that the
constants come first.

A trial with the growing list, with `main_on` in the place of `main`: 13 routines, 4867 bytes, and it prints the 95 primes. The proof
fits the limits as they are. `heather build` can't be told of `main_on` yet, so there is no test for this program. Every
`fn main` in the tests goes this way, though.

What is left is the limit for one routine. `Pages::take` alone takes 65 of the 100 million steps.
