# Working side by side

Which thread works where, and in what order branches are merged, as of 2026-12-24. The session that coordinates the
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

A small change in another area is fine if you say so in the commit. For a large one, ask its thread. Nobody has to ask Minus for either ("we should avoid *overly* constraining our subthreads", 2026-12-24). The kernel and the rules of the language are the exception.

## Where threads meet

- **`compile`, `Compiled`, `Answers` and `Frame`** in `lib/native/machine` are used by object files, which are on `master`. Machine code adapts them.
- **`lib/native/native.hthr`, `op.hthr`, `code.hthr` and `program.hthr`** are the language that reader, optimizer, machine code and
  ownership share. Say in the first line of the commit message if you change one, and why.
- **`docs/native/compiler-design.md`**: change only the section of your part. Longer text goes into a document of its own, with a link.
- **`work/native-way-down.md`** belongs to machine code. The others keep a note of their own.
- **The cache key** is computed from the checker's sources (`crates/k1-modules/README.md`), so nobody chooses one. A branch that still changes `KEY` by hand takes `master`'s line when it merges.

## Order

`master` moves to a commit of `claude/next` when the full suite on it is green. Whoever merges checks all of `lib/` on the merged state first, since two branches often fail only together. In the round of 24 December, 20:00 UTC:

- **For everyone:** `h.symm` and `h.trans(g)` in the library, tuples with names, `apply` and `if _` in proofs, ℤ, ℚ and ℝ as signs, `if a < b` for every type with a `Compare`. The checker no longer depends on which thread proves a theorem.
- **Compiler:** the class `Memory` with three memories, the step for owned blocks with the first pieces of its proof, a program's proof in one piece for each routine, short loops in one line of 64 bytes, and names from the source in the report.
- **The race:** seven larger programs, and four addresses for each measurement.

Next in line, each when its session says that it is ready. The first five follow the pass for `h.symm` at the moment ([how](../library/spelling-pass.md)):

1. `write` with a `Result`, then `cat` (files session). The files for the compiler are in.
2. Arguments of a program, and one law for how a value is kept (object files).
3. Vector registers with a product of two short words, and `Lanes::both_by` (instructions session).
4. One `Matrix` and one `Vector` on `Array`, written as `[[3, 2], [1, 4]]` (numbers session).
5. The regex files and the sketch of `grep` in the new style (editor session, [notes](../../work/library-style.md)). Then the library, folder by folder.
6. `Decidable(<)`, then the rest of the spelling pass over `lib/` by a script that can run twice (notation).
7. `rw` along `↔`, and then the trial for `Index(xs)` (issue session).
8. `claude/reader`, after it has merged `claude/next`.
9. `json_scan` below the limit again, by one of [two ways](../../issues/optimizer-looks-ahead-into-every-loop.md): `claude/next` waits for it. Questions 100 and 104 are in.

**The first larger program is a [grep](../../issues/grep-in-heather.md)** that can stand beside ripgrep. The files session makes the first step after `cat`, and the session for x86 instructions makes the patterns run.

What the others do now: ownership has proved that a program with `Vec`s does the same once its blocks lie in a heap (`Step_right`), and goes on with the output and the way into `heather build`. The race session looks for what makes `json_scan` too dear to prove, which holds up `claude/next`. The optimizer turns tests on one word into a tree, machine code makes the last call a jump, the memory session compiles the memory that asks Linux, the graph session lets Heather find what a loop keeps, and the speed session makes a new name in a basic module cheap. The reader brings `claude/reader` up to date and compares its machine code with today's.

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
