---
title: A program whose output waits in a page takes five times as long to build
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

Since the output of a program waits in a page, `last_first` prints two million numbers in 0.3 seconds, and it was 42 before. But building it takes 167 seconds, and it was 35. `hlex` takes 184.
In one full test run the build of `hlex` was refused: "`start` takes more than the 100 million steps that one proof may take".

`start` is what begins such a program: it gets the arguments, the pages and the memory, calls `main`, writes what is left in the page, and says the status. With the page it has become one large proof. `heather build` then looks for a routine to cut out, which means a second try from the beginning
(`a_program_with_a_vector_gets_memory_by_itself` in `crates/k1-cli/tests/objects.rs` counts the tries, and allowed one before).

Measured on be0355f68 with what came in after it, on 16 cores: `heather build lib/native/examples/last_first.hthr`, 593 seconds of CPU.

**What would help:** the parts of `start` that are the same in every program (writing out the page at the end, and the status after an error) as routines of the library, with their code and their proof made once. Then `start` only has calls.

**Found on 2026-12-25:** the page isn't what makes `start` large, the program is. `main` was written into it, so all of `last_first` was one proof of over 100 million steps, and `start` had 85 million after `say` was cut out. The search for something to cut never tried `main` itself. Now it does so first, if `main` takes no `args`. So `start` stays small, whatever the program does. Writing out the page, `Output::fill` and `flush`, are routines of their own already, with 67 and 44 million steps in every program ([[library-routines-are-proved-again-in-every-program]]).

An edit of `last_first` takes 53 seconds on 4 cores, and 40 if nothing has to be tried first. *Left:* a `main` with `args`, for which the routine would have to take the address and the bytes of the stack, and the first try, which ends in a refusal after each edit.
