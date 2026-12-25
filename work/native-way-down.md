---
title: Heather functions as proved machine code
reviewed: 2026-12-24
---
## Done when
Every function that `by read` accepts compiles to x86-64 bytes, with a theorem that calling the bytes gives what the function gives. A C program can link the result.

## Evidence
- `sum` over a list of words is 42 bytes of machine code, the same loop as gcc's, and `sum_right` says that calling them returns `sum(xs)`, wherever the code, the stack and the buffer are.
- `twice_right` says the same for a routine that calls another, and `fibonacci_room` how much stack a recursive one needs: three words for each level.
- `needs_no_plan`: the choice of registers is never a reason to refuse a routine. If a plan doesn't pass, there is code that keeps each word in a slot of its own.
- Every routine in `lib/native/examples` compiles, among them those with calls.
- Tables of constants lie in front of the code, once in each file. `crc32` with its table of 1024 bytes gave the same as a plain C version for 3,000 buffers. `constants_there`: every table that a program uses is found.
- Arguments beyond the sixth word are on the stack, as in C, and results beyond the eighth or ninth as well. No number of them is a reason to refuse a routine. Functions of 8 to 11 words that call each other gave the same as C for 20,000 random inputs each.
- Preconditions and overlapping buffers are tested at a call from C also for functions with more than six words of arguments. The test finds the others on the stack, and gives them back. It may use a table of constants.
- A buffer may be one of several, depending on a test, in a loop that swaps two, or after a recursive call. The compiler knows which ones it can be, and a C program has chosen between buffers and tables.
- Words that only wait for the end of a loop are saved before it. `matmul_32` has no saves in its loops, and runs in 3.3 cycles for a product and not 4.1.
- Counting ones and zeros needs no newer processor. The three operations were compared with C at each width, for 2 million inputs.
- `sum`, `memchr`, `memcmp`, `memcpy`, binary search, `sort`, division at every width and `twice` were each called 200,000 times from C, with the same answers and with all registers that C wants back unchanged. `fibonacci`, `side` and `add_up` ran for all small arguments.
- `copy_over` in a program is one `rep movsb`, and as fast as gcc's `memcpy` from 4 KiB on. Its code isn't the compiler's own (`Given::copy`), and `copy_serves` proves it. The optimizer can call it, too.
- All 28 programs of [the race](../bench/results/README.md) compile, with the reader and the optimizer as they are on master.
- The pieces of a routine may stand in any order (`order_right`), so a loop has one jump in each round. A word that is clear above isn't cleared again. `x / 10` on `u64` can be a product: `both_halves` and `tenth` gave the same as C for 2 million inputs.
- A whole program is proved, too: `hello` and a small `cat` (`pass`) of `lib/native/examples` run on Linux without C, a linker or `libc`, and `main_works` says what they ask for, whatever Linux answers. Both come from ordinary functions in Heather.
- A function may hand on a part of a buffer: `prefix` and `suffix` are operations, and the part keeps the number of the whole one.
- A short test of a loop stands at the end of each arm that goes on with it, a stored word that the next round reads has its address first, and a constant is stored without a register. `bubble_pass` went from 4.9 cycles for each item to 1.7 (gcc 1.3), and `utf8_valid` from 3.8 to 1.7. None of these can make code wrong: they are guesses before the proof.
- A loop of up to 64 bytes lies in one line of the processor if that can be had. `matmul` takes 1.3 cycles for a product there, and 2.2 elsewhere. The gap in front of a routine is a part of the proof about the file.
- An item of a packed block is read or written with one `mov` of its width (`load_item`, `store_item`, `peek`, `poke`; `machine/item_bytes`, `item_access`, `later_word`). Filling a block of bytes takes half the time.
- A routine for a list of bytes works on a packed block, with vector registers (`Entrance.item`, `machine/item_runs`). `a_routine_for_bytes_works_on_packed_memory` runs one that reads and one that writes for 70 lengths.
- `peek` and `poke` do that in the memory that Linux gave while the program ran, also for whole words. A sum over a list there takes a quarter of the time or less.
- A call of a tiny routine becomes its code (`placed_runs`).
- A number that is too large for an instruction has a register of its own, and is loaded once before a loop (`constant_word`, `is_written_again`). `fnv1a` takes 6 instructions for a byte, as with gcc.
- Words that live through a division in a loop stay out of `rax` and `rdx`, and those that live through a shift by a word out of `rcx`. `radix_sort` is faster than with gcc -O2.
- A call of a routine by itself at its end is the next round of a loop, also if something is added to what it returns (`looped_runs`, `summed_runs`). `queens` went from 12.8 cycles to 9.0, and `fibonacci` takes half the time.
- If the direction flag was clear at the call, it's clear at the return, and nothing is assumed about the caller (`Still_up` in `frame`).
- Values of 128 bits go to the vector registers (from the x86 session).
- The last full `scripts/test` was on a9057292b: 1378 passed, 1 failed, 12 ignored. The failure was `examples/world/hgrep.hthr`, which failed without this branch too and passes since.
- A loop that pushes to a list on the heap, with the test and the store in place, takes 14 instructions for a round. Its 500 squares were right when C called it.
- The proof about a whole program is put together from one for each routine (`pieces_compile`), so only a single routine can be too long. The program with a growing list, 13 routines, was built that way in a trial.
- `program_good`: every line of a program below 2 GiB has bytes. `compile` tests only the length.
- `always_fits`: the look ahead at buffers and the translation never disagree, for programs with any loops and calls. `has_code` lists what can keep a routine from having code.

## Remaining
- Refused: changing a table of constants.
- No test that can refuse a program is only the compiler's any more. Section 10 of the design lists those that are left, which are up to the author.
- Blocks of the heap become a buffer and words before machine code is made, so they need no new instructions. [What they need for good code](../docs/native/compiler-design.md#what-blocks-will-need) is written down. An address that is a [number of the program](../issues/native-heap-at-a-known-place.md) would free three registers. Until that step exists, a program with an `Owning::Op` is refused.
- Outside loops, words that live across a call go to the stack. A last call isn't a jump. A word is moved more often than needed [around a call to the outside](../issues/native-moves-around-given-calls.md).
- Nothing follows the processor model yet. A routine starts where its short loops lie in one line of 64 bytes (`starts`), but there are no gaps between its loops. The times of `parse_decimal` still [depend on its address](../issues/native-loop-placement.md).
- Object files are in a [note of their own](native-object-files.md).

## Decision
None is open. Questions 8 to 13 at the end of the [design](../docs/native/compiler-design.md) have their answers there.

## Resume
In this order: a run of items [in a room of fixed size](../docs/native/compiler-design.md#items-of-1-2-and-4-bytes-in-words), as an operation; [the time of a proof](../issues/native-registers-and-bytes-cost-half-the-proof.md), of which registers and bytes are half; the heap at a [known place](../issues/native-heap-at-a-known-place.md), once the step from blocks to a heap exists; last calls of other routines as jumps; the moves around a call. [Short jumps](../issues/native-short-jumps.md) make the code 12% smaller and no faster, so they can wait. Before you believe a time of `scripts/race`, look at the number of instructions, and at [where the code is](../issues/native-loop-placement.md).

The other threads are in [parallel work](../docs/infrastructure/parallel-work.md).

## Handoff
- `lib/native/machine/`: `select` and `selected` (words), `sequence` and `counted` (counting bits), `plan` (guess), `assign` (test and proof), `slots` (code that needs no plan), `order` (which piece comes next, a guess), `place` and `laid` (jumps, for any order), `high` (which bits are clear), `multiply` (products with a small constant), `divide` (division and long products), `encoded` (bytes), `called` (the frame and the return), `direction` (the flag DF), `ahead` (addresses before a stored word), `room` and `main` (a whole program), `given` and `given_right` (system calls), `wide` and `row` (vector registers), `finished` (one routine), `no_plan` (`needs_no_plan`).
- `Native::Bytes`, that every line has bytes: `finds`, `found` and `found_wide` (the encoder has a form), `has_bytes` (each instruction), `hand_lines` (jumps), `all_lines` (the layout), `slots_there` and `select_there` (the code without a plan, and constants), `routine_there`, `program_there`.
- Code that isn't the compiler's own: `given` (what there is, and its bytes), `given_right` and `copy_right` (what each does), `given_served` (that a program may call them), and `lib/native/copies.hthr`.
- Buffers: `names` (which ones a number may mean), `renamed` (what that says about stores), `landed` (at labels).
- Calls: `convention` (what a routine changes and keeps), `across` (what a call means to the caller), `callee` and `called_back` (that the call instruction does this), `parts` (a program and its stack), `program` (`compile`) `agrees` and `settled` (the look ahead is right), and `compiled` (the theorem).
- [[native-reader-one-loop-for-all-values]], [[x86-import-changes-number-operators]] and [[constructor-pattern-depends-on-loaded-modules]] came up on the way.
- To see bytes or listings, write a definition and print it: `scripts/capped target/release/examples/print lib target/k1-cache FILE NAME,NAME` (`crates/k1-bench/examples/print.rs`).
