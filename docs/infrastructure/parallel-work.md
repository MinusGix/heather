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

`master` moves to a commit of `claude/next` when the full suite on it is green, here or on GitHub. Whoever merges checks all of `lib/` on the merged state first, since two branches often fail only together. `scripts/master-status` says which commit that is.

**All files were written again in the night to 25 December,** in three commits: the functions about lists and numbers as methods (1017da9a4), one spelling (de33faf50) and one layout (be0355f68). The message of each says how an older branch follows. From now on `heather fmt` decides about line breaks, and `heather check` warns about `()`.

What that night brought besides:

- **Programs from their plain source:** [hgrep](../../examples/world/hgrep.hthr) with vector registers, [last_first](../../lib/native/examples/last_first.hthr) with a vector that grows and no word about memory, and [hlex](../../examples/world/hlex.hthr), Heather's lexer. Their output waits in a page.
- **Proofs that write themselves more often:** a loop's claims are found, `ground` finds what an `∃` speaks of, `rw` goes along `↔` and below binders, and a parser says by itself what it reads.
- **`heather build`** compiles only what has changed, and can choose for a processor that was measured with `heather processor`.

Next in line:

1. Builds with a page for the output are slow: `start` is one large proof ([issue](../../issues/start-with-a-page-is-one-large-proof.md), files session).
2. A missing or needless `()` as an error, and then `test` (question 433), each after its full suite (notation session).
3. `Vec` in a program, with `RawVec` in its place (memory session, question 116).
4. The grep: a line longer than the page, whole folders, two letters of a pattern (files and instructions sessions).
5. The lexer's files as somebody reads them for the first time, then a plan for the parser (the session for the lexer).
6. A proved shortcut for the Lean checker (kernels session), and `Index(xs)` as a trial (issue session).
7. Questions 105, 106 and 123 for Minus.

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
