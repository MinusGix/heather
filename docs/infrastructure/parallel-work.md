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
| **Ownership** | its design, `examples/compiler-sketch/` | ownership, memory model | Designs, prototypes and now `lib/native/owning/`, on `claude/owning`. New operations in `op.hthr` only when reader, optimizer and machine code have no objections |
| **The outside world** | `lib/std/world/`, and its [design](../language/outside-world-design.md) | files and terminal | Nobody else changes them |
| **The processor's view** | `lib/x86/Thread/Act.hthr`, `Eager.hthr`, `Touches.hthr`, `Insn/` | more instructions. System calls and whole runs in the same folder: files and terminal | the same. Machine code only uses them |
| **Measuring compiled code** | `bench/` | nobody at the moment. The race is on `master`: `scripts/race` | It changes nothing in `lib/native`, and tells the thread whose part is slow |
| **Kernels** | `crates/k1`, `crates/k1-arena`, `lean/` | kernel review. That data types keep the logic consistent is proved. One commit of `claude/nice-einstein-bw01bs` waits for [question 101](../questions.md) | Nobody else changes them |
| **Tactics for numbers and words** | `crates/k1-omega`, `ground` | speed | Others file an issue |
| **New mathematics** | `lib/std/analysis/functions/` (sine, `exp` and so on). `lib/std/number/`, `cost/`, `finite/`, `graph/` and `memory/` are on `master` | number theory | One folder or two for each thread, all of it new. What is missing in existing files goes on a list, and small additions there are fine |
| **Real functions** | `lib/std/num/creal.hthr`, `lib/std/analysis/real` and new files beside it | number theory | Nobody else changes them |
| **Matrices** | `lib/std/linear/`, new | number theory. Its design comes first, and then one file for Minus to read | the same |
| **Maps and trees** | `lib/std/data/tree`, `map`, `heap`, `graph`, `uf` | issue cleanup, on `claude/blissful-goodall-qb1x8u` | the same. Each type carries the proof that it is well formed |
| **Memory in the library** | `lib/std/memory/` | memory model | the same |
| **Library** | the rest of `lib/std` | nobody yet | Waits for the spelling pass. Then it is split by folder |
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

On `master` are the optimizer, the reader that reads each loop once, object files, a proof about the program that `heather run` starts, machine code whose loops test at their end and that can
lend a function the output, a heap, the system calls of a whole run, a small `cat`, interval trees, AES and GCM, loops over lanes, Dijkstra on any graph, a register allocator that spills only if
needed, UTF-8 and edit distance, the functions on real numbers with their digits, one product on ℕ (`*` computes), `rw` along the ≈ of each part, the ownership prototype with its check for whole
programs, the Lean proof that data types keep the logic consistent, and a choice between two words without a jump.
`claude/next` holds what is being tested together before it goes there: matrices and their symbols, `d ∣ n` and `λ => e`, patterns that name their fields, undo and congruence closure, a check that
shows every error, and slices in the ownership prototype.

1. The rule for instances (question 286), which merges `claude/next` first, since both changed how an operator finds its meaning.
   Then `heather run` in less than 2 seconds, a `cat` with file names, and a heap for large blocks, in whatever order they are tested. Each merges `master` first.
2. Repairs to language features that the change of kernels lost. The editor, private instances, and a name that never means another declaration are in.
3. The spelling pass over `lib/`. No other branch may have open changes there.
4. Library work, many threads at once, one folder each.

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
whether master has it too, and how you know.
