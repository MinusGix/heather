# Working side by side

Which thread works where, and in what order branches are merged, as of 2026-12-25. The session that coordinates the
others keeps this up to date, merges tested branches into `master` and pushes it. Everyone else pushes only their own branch.

## Areas

| Area | Files | Threads | Rule |
| --- | --- | --- | --- |
| **Language** | `crates/syntax-v2`, `crates/elab-v2-arena`, `crates/k1-modules` | notation, speed | Everything meets here. One branch is merged at a time |
| **Reader** | `lib/native/read.hthr`, `forms.hthr`, `crates/elab-v2-arena/src/tactics/read*` | reader | Only this thread changes them |
| **Optimizer** | `lib/native/optimize/` | optimizer | the same |
| **Machine code** | `lib/native/machine/` | machine code | the same |
| **Object files** | `lib/native/object/`, `crates/k1-cli/src/build/` | object files | the same |
| **Ownership** | its design, `examples/compiler-sketch/` | ownership, memory model | `lib/native/owning/`, on `claude/ownership-design`. It also changes what it needs in the rest of the compiler |
| **The outside world** | `lib/std/world/`, and its [design](../language/outside-world-design.md) | files and terminal | Nobody else changes them |
| **The processor's view** | `lib/x86/Thread/Act.hthr`, `Eager.hthr`, `Touches.hthr`, `Insn/` | more instructions. System calls and whole runs in the same folder: files and terminal | the same. Machine code only uses them |
| **Measuring compiled code** | `bench/` | the race: `scripts/race`. At the moment it makes `[A; n]` in the library | It changes nothing in `lib/native`, and tells the thread whose part is slow |
| **Kernels** | `crates/k1`, `crates/k1-arena`, `lean/` | kernel review. That data types keep the logic consistent is proved. One commit of `claude/nice-einstein-bw01bs` waits for [question 101](../questions.md) | Nobody else changes them |
| **Tactics for numbers and words** | `crates/k1-omega`, `ground` | speed | Others file an issue |
| **New mathematics** | `lib/std/analysis/functions/` (sine, `exp` and so on). `lib/std/number/`, `cost/`, `finite/`, `graph/` and `memory/` are on `master` | number theory | One folder or two for each thread, all of it new. What is missing in existing files goes on a list, and small additions there are fine |
| **Real functions** | `lib/std/num/creal.hthr`, `lib/std/analysis/real` and new files beside it | number theory | Nobody else changes them |
| **Matrices** | `lib/std/linear/`, new | number theory, on `claude/matrices` | the same |
| **Maps and trees** | `lib/std/data/tree`, `map`, `heap`, `graph`, `uf` | issue cleanup, on `claude/blissful-goodall-qb1x8u` | the same. Each type carries the proof that it is well formed |
| **Memory in the library** | `lib/std/memory/` | memory model | the same |
| **Library** | the rest of `lib/std`: `text`, `parse`, `core`, `num`, `data/list` | editor session, [folder by folder](../library/program-and-proof-style.md#5-what-a-finished-file-reads-like) | What a script can do comes from `scripts/respell` (notation), so that branches can follow |
| **Records** | `issues/`, `work/`, `docs/roadmap.md` | issue cleanup | Others touch only the issues of their own work |
| **Scripts** | `scripts/`, `.github/` | scripts | |

A small change in another area is fine if you say so in the commit. For a large one, ask its thread. Nobody has to ask Minus for either ("we should avoid *overly* constraining our subthreads", 2026-12-24). The kernel and the rules of the language are the exception. [Take the initiative](../agent-policy.md#take-the-initiative) says more.

## Where threads meet

- **`compile`, `Compiled`, `Answers` and `Frame`** in `lib/native/machine` are used by object files, which are on `master`. Machine code adapts them.
- **`lib/native/native.hthr`, `op.hthr`, `code.hthr` and `program.hthr`** are the language that reader, optimizer, machine code and
  ownership share. Say in the first line of the commit message if you change one, and why.
- **`docs/native/compiler-design.md`**: change only the section of your part. Longer text goes into a document of its own, with a link.
- **`work/native-way-down.md`** belongs to machine code. The others keep a note of their own.
- **The cache key** is computed from the checker's sources (`crates/k1-modules/README.md`), so nobody chooses one. A branch that still changes `KEY` by hand takes `master`'s line when it merges.

## Order

`master` moves to a commit of `claude/next` when the full suite on it is green, here or on GitHub. Whoever merges checks all of `lib/` on the merged state first, since two branches often fail only together. `master` is at da162cd00 since 25 December, 01:00 UTC, with 1,355 tests passed. It has, among others:

- **Programs:** `cat` as a program with files by name, arguments and its errors. `hgrep` in the source. A program that asks Linux for memory as it needs it (`memory: &mut Growing`), and `RoomVec`, the vector that the reader will read.
- **For everyone:** `Decidable(<)` in signatures, `A.det()` and `A.solve(b)`, `apply` with values, a pattern in a `λ`, `[x, ..rest]`. A new theorem in a basic file is checked in about 2 seconds.
- **Compiler:** calls of tiny routines become their code, and `heather build` chooses which functions become routines.

Next in line, each when its session says that it is ready:

1. A program says its name when it fails (object files), and routines that are cut out before a proof is too much (optimizer). Both meet the memory's join in `program.rs`.
2. Instance search that finds what a parser reads (style thread), then the seven files of `lib/std/parse` in that shape.
3. `claude/reader`. After it nothing else that changes `tactics/read`, until `Slots<u64, n>` is read as a block. Then a program can write `Vec`.
4. One word of the memory from Linux in place (machine code), `heather build` that provides the memory by itself (memory), and packed blocks (ownership).
5. `hgrep` as a program: the status of an error (question 168), `starts_with` and `contains` in the library, and the fast search, then patterns, with the comparison for question 164 (instructions session).
6. `List::map` and the others as methods, in one move, after 3 (editor session). Then the spelling pass over `lib/` by `scripts/respell` (notation).
7. `rw` along `↔`, and then the trial for `Index(xs)` (issue session).
8. Heather finds what a loop keeps (graph session, question 429).
9. `impl Write` and `test` (questions 432 and 433, notation session), and the layout of `heather fmt` as decided in 434 (style thread). Then the pass over all files, below.

**The first larger program is a [grep](../../issues/grep-in-heather.md)** that can stand beside ripgrep. The files session makes the first step after `cat`, and the session for x86 instructions makes the patterns run.

What the others do now: the speed session looks at why `heather build` opens the whole library. The race measures. The kernels session finishes the Lean checker over `x86` and `native`. The numbers session makes `rw` say no without computing first.

**One pass over all files comes when the open branches are in.** It takes everything together that touches nearly every file, so that it happens once: the old spellings and `()` (`scripts/respell`), `xs.map(f)` and its like, `impl Write`, `test`, and last the new layout of `heather fmt`. Everybody pushes and pauses for it. Branches that are still open afterwards run the same scripts over their own files and merge then.

## What starts next

When a thread finishes, the next one in this list starts that isn't waiting for something.

| | Work | Waits for |
| --- | --- | --- |
| 145 | ARM: the view of one thread. The [design](../native/arm-design.md) is written, by the thread of the race | nothing, but it isn't urgent. Minus wants the view proved, so a machine with several ARM processors is part of it. Question 271 in [questions.md](../questions.md) comes first |
| 146 | Several threads: whoever holds a lock can reason as if alone | step 4 of [ownership](../language/ownership-k1-design.md#12-the-order-of-work-and-the-questions) |
| 149 | Tactics written in Heather | nothing any more: Minus agreed on 2026-12-24. Reading for `ring` by instances comes first, after the rule for instances. The [comparison of designs](../metaprogramming/tactics-in-heather-design.md) is written |

A library thread first finishes one file for Minus to read. The others are written like it.

## A branch is ready

when current `master` is merged into it, the full `scripts/test` has run on that commit, and the message of the commit says so with the counts. If something fails, say
whether master has it too, and how you know. Then run `scripts/try-merge`: it merges your commit into today's `claude/next` in a checkout of its own, checks `lib/`
and runs the tests that branches break for each other. Say in your message which commit of `claude/next` that was.

**Only the race session commits `bench/results`.** `scripts/race` writes more than thirty pages, and two branches that both have them conflict in each. Whoever wants to
see what a change brings runs the race and says the numbers in the message of the commit, or in the issue. The pages are written again from `claude/next`.
