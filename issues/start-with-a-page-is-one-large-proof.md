---
title: A program whose output waits in a page takes five times as long to build
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-31
---

Since the output of a program waits in a page, `last_first` prints two million numbers in 0.3 seconds, and it was 42 before. But building it takes 167 seconds, and it was 35. `hlex` takes 184.
In one full test run the build of `hlex` was refused: "`start` takes more than the 100 million steps that one proof may take".

`start` is what begins such a program: it gets the arguments, the pages and the memory, calls `main`, writes what is left in the page, and says the status. With the page it has become one large proof. `heather build` then looks for a routine to cut out, which means a second try from the beginning
(`a_program_with_a_vector_gets_memory_by_itself` in `crates/k1-cli/tests/executables_with_memory.rs` counts the tries, and allowed one before).

Measured on be0355f68 with what came in after it, on 16 cores: `heather build lib/native/examples/last_first.hthr`, 593 seconds of CPU.

**What would help:** the parts of `start` that are the same in every program (writing out the page at the end, and the status after an error) as routines of the library, with their code and their proof made once. Then `start` only has calls.

**Found on 2026-12-25:** the page isn't what makes `start` large, the program is. `main` was written into it, so all of `last_first` was one proof of over 100 million steps, and `start` had 85 million after `say` was cut out. The search for something to cut never tried `main` itself. Now it does so first, if `main` takes no `args`. So `start` stays small, whatever the program does. Writing out the page, `Output::fill` and `flush`, are routines of their own already, with 67 and 44 million steps in every program ([[library-routines-are-proved-again-in-every-program]]).

An edit of `last_first` takes 53 seconds on 4 cores, and 40 if nothing has to be tried first. *Left:* a `main` with `args`, for which the routine would have to take the address and the bytes of the stack, and the first try, which ends in a refusal after each edit.

## What was done, on 25 December

The end was a call already (`Errors::closes`). Dear were two other parts, which each program had written out in `start`. Both are routines now, in [paged.hthr](../lib/native/paged.hthr):

| | before | now |
| --- | --: | --: |
| `for piece in &mut input`, the reading in it (`StandardInput::piece`) | 21 million steps | 6 |
| where the stack begins, for a program that reads and prints (`stack_from`) | 9 | 3 |

`start` of `last_first` takes 74 million steps, so it is made at the first try again. On 4 cores the first build takes 40 seconds and the next ones 19. `hgrep`: 37 and 16.

## What takes the rest

**Of the 74 million steps for `start` of `last_first`** (measured by stopping the compiler after each phase):

| | million |
| --- | --: |
| the optimizer | 13 |
| the words, and what the routine changes | 1 |
| which word is in which register (`choose_plan`) | 27 |
| the moves between them (`assign`) | 6 |
| **the bytes of the instructions** | **21** |
| the tests of these, and the rest | 6 |

- *An instruction takes about 40,000 steps to encode,* and each is encoded only once. The general encoder looks for the shortest form. The programs use few forms, so a quick way for `mov` and `add` between registers, proved to be the same, could save most of it.
- *The registers* take more than twice as long for a routine that is twice as long.
- *A call with a `?` in `main` costs 5 to 7 million,* since each way out carries all words that are alive. So a program is made faster if its `main` only has calls.

**Of a first build,** about 25 seconds of processor time are for the library's routines, 600 million steps for `hgrep`. They are the same in every program and kept for the next one. They could be worked out where "Checking the compiler" is done, once for each version of Heather.

`hlex` still needs a second try, and takes 92 seconds the first time: `Automaton::wide` is over the limit by itself.

## 🔴 ALSO FAILING ON MASTER

On a clean checkout of `5fcd8dd7a60c21f2f86a976e6cc8071cbf961326`
the following run gave 0 passed, 1 failed and 10 filtered out.

```sh
scripts/test --isolate heather-k1-cli executables_with_memory a_program_with_a_vector_gets_memory_by_itself
```

The assertion in [executables_with_memory.rs](../crates/k1-cli/tests/executables_with_memory.rs#L124)
counts four opens of the library. It allows two. The same assertion
reported three in the broader run at `bfae19766`. These counts
can vary. The test stops there, before running the generated program
on its inputs. An excess count on its own says nothing about the
program's answers.

On 31 December the same isolated test at clean master
`99090f71e715fc7d8db78a3b6ccf29738470d160` gave 0 passed,
1 failed and 10 filtered out. The build profile again recorded
four opens across the jobs. The assertion still allows two.
