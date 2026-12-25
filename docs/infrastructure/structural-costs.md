# Why checking the library costs what it does

What makes `lib/std`, `lib/x86` and `lib/native` expensive to check, apart from
slow code in the checker, and five proposals. The second and the fifth are built. The
question behind each one was whether the work should exist at all.

Measured on 2026-12-24 at `a21021ce8`, on a cloud machine with four cores and no
instruction counter. **Steps** are those of the elaborator and of the kernel. They
hardly vary. **CPU seconds** are averages of three rounds in turns, from an empty
cache, and vary by about 10%. What was sped up before is in
[the report on the check-speed branch](../../perf/2026-12-check-speed.md).

## In short

| | Proposal | Measured gain | What it needs |
|---|---|---|---|
| 1 | Don't check imports again, and load definitions only when they are opened | x86 −17% CPU time, std −12%, native −12% | a small change in the fast kernel, one in the loader |
| 2 | Replace a few dozen proofs by general lemmas | native −35% kernel steps, −25% CPU time; x86 −14% elaborator steps, −14% CPU time | **built** |
| 3 | `ground`: try without unfolding first | x86: 7% of the elaborator's steps, most of them from a mistake found on the way | **built**, but not the part about independent cases |
| 4 | Let `omega` know signs, sizes and extension of words | no time. Shorter lemmas, and no proofs per bit | **built** |
| 5 | Compute the cache key from the sources | no time. Rules out a kind of mistake | **built** |

Proposals 1 and 2 were not measured together. I expect most of both gains to
add up, since they concern different work.

## What a person waits for

Measured on 2026-12-24 on four cores, at b96e52160 of `claude/check-speed`. The library is checked already, except in the last two rows
of the first part.

| | Seconds | CPU seconds |
|---|---:|---:|
| **After one change in a file of `lib/`,** until all of std is checked | | |
| nothing changed | 0.14 | 0.26 |
| the proof of a theorem in `data/list/list.hthr` | 0.3 | 0.6 |
| a new theorem in `graph/kruskal.hthr`, which 3 modules import | 0.6 | 1.0 |
| a new theorem in `data/list/list.hthr`: 2 of 1,220 modules are checked again. It was 1,048, in 54 s | 2.1 | 5.1 |
| a new theorem in `num/nat.hthr`: 4 modules. It was 1,159, in 58 s | 2.0 | 4.9 |
| **`heather build`** | | |
| one function, `(x + y) / 2` | 2.0 | 3.9 |
| the program that writes `Hello!` | 2.2 | 4.3 |
| `cat` with error messages, 15 routines ([executables_with_files.rs](../../crates/k1-cli/tests/executables_with_files.rs)), nothing changed. It was 23 | 0.2 | 0.4 |
| the same after a change in `main`, in a text, or in a function that it calls. It was 23 | 10 to 11 | 17 to 18 |
| a function with a type error | 1.2 | 2.7 |
| **A test while working on the checker** | | |
| `scripts/test -p heather-k1-cli --test ground`, after a change in the elaborator | 24 | 61 |
| the same again | 0.9 | 1.7 |

**The largest part of each:**

1. **A new name in a module that many import.** This was the largest cost, and is **built** now: a module says what it asked
   its imports for, and is checked again only if an answer would differ
   ([what a module saw](../../crates/k1-modules/README.md#what-a-module-saw)). The 2 s that are left go to opening all the modules
   that import it, to ask that question. A receipt doesn't know enough to answer it. An empty cache takes as many instructions as before
   (+0.1% for `list.hthr` with its imports).
2. **For a program, the kernel's work, and not opening the library.** Of the 23 s for `cat`, 8 went to reading `main` 17 times for questions about other
   routines, 8 to running the compiler for 15 routines, one after another, and 8 to checking a theorem for each of them, on one core. Only 2 were for the library.
   **Built:** the function is read once. Each routine is compiled by itself and the build links them, so answers can be kept, and only what changed is compiled.
   The theorems are checked on all cores. And a build in which nothing changed takes its files from the cache.
   Of the 10 s that are left after an edit, about 3 are for the proof, which says something about the whole program in each theorem
   ([issue](../../issues/proofs-about-routines-name-the-whole-program.md)), 3 for loading what the questions mention, 1.3 for opening the library, and the rest for the routines that changed.
3. **For one function, opening the library.** With `--timings` on one core, 3.0 of the 4.8 s for one function go there, and 1.4 to the
   five questions to the compiler. The kernel's check of the proof about the bytes is under 0.1 s. A build asks the
   compiler, so it needs its modules, and for that all modules behind them are opened: each text is parsed (1.35 s), and for each
   module all that it imports is listed once more (1.9 s), only to compute the name of its cache file. Its receipt has said before
   that nothing changed. The same happens in `heather run`, in the editor, and for each file that a check looks at again. A type error is
   found only after that, too.
4. **Compiling the checker.** 23 of the 24 s are for that, the crate of the elaborator above all.

**What the tests spend.** One full run takes 3,170 CPU seconds in 136 files. These have 77% of it:

| File | CPU seconds | |
|---|---:|---|
| `library.rs` | 578 | the small kernel on all of std |
| `objects.rs`, `race.rs`, `projects.rs`, `front_door.rs` | 500, 419, 224, 151 | many builds, each of which opens the library |
| `remembered.rs` | 300 | the fast kernel works out again what it remembers |
| `read_back.rs` | 275 | each statement printed and read again |

So opening the library is what one build and four of the seven dearest tests have in common.

## Where the time goes

CPU seconds of a check from an empty cache:

| | std | x86 | native |
|---|---:|---:|---:|
| Elaborator, without tactics | 24% | 14% | 7% |
| Tactics | 11% | 26%, all `ground` | 14% |
| Kernel, for the module's own declarations | 16% | 28% | 49% |
| **Imports**: planning, loading, checking again | **22%** | **22%** | **23%** |
| Writing results | 17% | 8% | 5% |
| Parsing and the rest | 10% | 2% | 2% |

(native was measured while other programs ran, so trust its shares less.)

A few declarations carry much of it. The 20 most expensive ones are 20% of the
time for declarations in std, 23% in x86 and **75%** in native.

### Source size against term size

A term is counted with equal parts shared, and written out as a tree.

| Declaration | Source | Shared | Tree | Elaborator | Kernel |
|---|---|---:|---:|---:|---:|
| native `dividend_is` | 12 lines, `bv_decide` | 129,000 | 420 million | 0.8M | **59.9M** |
| native `quotient_cut` | `bv_decide` | 78,000 | 350 million | 0.4M | 37.4M |
| x86 `Head::evexP_reads` | 4 lines, `ground` | **522,000** | 29 million | 13.7M | 6.3M |
| x86 `Fits::regFits_rex` | 3 lines, `ground` | 19,300 | 3.8 million | **18.0M** | 6.4M |
| x86 `Fits::rex_rex2` | 29 lines | 7,000 | 270,000 | **20.7M** | 0.4M |
| x86 `decodes_arithmetic_withCarry` | 190 lines, 28,000 characters | 8,500 | 210,000 | 12.9M | 13.4M |
| std `BvTests::shift_right_at_most` | 1 line, `bv_decide` | 23,700 | 37 million | 0.1M | 12.5M |

There are three different reasons:

- **`bv_decide` proves each bit by itself.** The five dearest theorems about
  division are 192 of native's 323 million kernel steps.
- **`ground` splits on things that don't matter.** `regFits_rex` is a claim about
  `&&` and `||`. `ground` opens the calls in it first and makes about 2,900 splits.
- **Proofs written out once per operand size.** The four theorems
  `decodes_arithmetic_alu_b8` to `b64` are nearly the same text.

### What grows too fast

Each program was checked at several sizes. The factor is for twice the size,
unless it says otherwise.

| Program | Factor | |
|---|---:|---|
| `ground`, a sum of `if b_i { 2^i } else { 0 }` | **2.3 to 2.7 for one more `if`** | exponential |
| the same claim with numbers `f_i <= 1` instead of `if` | 1.2 to 1.5 for one more, 2.4 for twice | nearly linear |
| `bv_decide`, `neg(x) == complement(x) + 1` | 2.2 to 2.6, but 6.3 from 64 to 128 bits | |
| `bv_decide`, shift by a word | 2.7 to 3.8 | |
| `ring`, a sum of 32 variables | 5.9 | it gives up on `(a+b)^4 = (b+a)^4` |
| constructors, number patterns, class hierarchies, `simp`, `rw` | 3.3 to 3.9 | known, `scripts/perf` watches them |
| `omega` chains, facts that aren't used, `k` alternatives | about 2 | linear |

`scripts/perf` watches `bv_decide` with `x + y == y + x`, which costs the same at every
width, and since then also with `neg(x) == complement(x) + 1`, which doesn't.

### What an ideal checker would need

The median declaration of std costs 1.4 µs for each node of its finished term. If
all did, std's 2.0 million nodes would take 2.8 s, and with parsing and writing
perhaps 4 s, instead of 13.4 s. For x86 it would be about 12 s instead of 91 s.
This is an estimate, not a lower bound. Checking all of std once with the kernel
alone would give a better one, but that wasn't measured.

The largest gaps:

- **std: imports**, 3.0 s of 13.4 s.
- **x86: expensive declarations.** The average costs 13 µs for each node, six times
  the median. Then imports, 20 s of 91 s.
- **std: writing results**, 2.3 s. A finished term is copied out of the kernel, copied again
  with new numbers, encoded, hashed, and then encoded once more. The hash alone,
  with its copy, is 7% of std in a profile. Writing the bytes once from the kernel's own form
  and hashing those should save most of that. This is a sixth idea, and smaller.
For types it is done: they are hashed from the kernel's form (`crates/k1-modules/src/content.rs`), which paid for comparing
every import with what was checked. Definitions and proofs still have the other hash.

## 1. Imports: check once, load when needed

Each module has a kernel of its own and puts everything into it that its imports'
statements and definitions mention, directly or not.

| | std | x86 | native |
|---|---:|---:|---:|
| Imported terms, counted in each module | 35,600 | 376,400 | 94,100 |
| Different ones | 5,400 | 12,500 | 8,100 |
| Each is loaded and checked, on average | 6.6 times | **30 times** | 11.7 times |

In x86, 333 of 637 modules spend more than half of their time on this. And only
**7.3%** of the definitions loaded in x86 are ever opened by the module's own
work (std 24%, native 5%). The rest are there because the kernel, checking them
again, needs whatever they mention.

**Does checking again add safety?** Little. Imported theorems come in without
their proofs already, so a module trusts the cache for every one of them. A false
theorem in the cache would go unnoticed today. Only definitions are checked again.

I tried both parts in throwaway builds:

| CPU seconds | Today | Without checking again | and opened definitions only |
|---|---:|---:|---:|
| std | 14.0 | 12.7 | 12.3 |
| x86 | 93.6 | 82.2 | **77.4** |
| native | 26.8 | 22.4 | 23.6 |

The last column got the list of opened definitions from an earlier run. So it is
the best case: a real loader has to notice when one is needed. All of std, x86 and native
checked, and the cache was the same, byte for byte. With only the first part, 1 of
1,034 stored modules and 44 of 919 receipts differed, because declarations started again at
other places. That is the known problem in `issues/declarations-restart-for-imports.md`.

**Costs.** The fast kernel needs a way to take a declaration that was checked
before, and to say "I need the body of this one". `heather replay` and the small
kernel stay as they are and still check everything. `docs/trust-base.md` has to say that
definitions, like theorems, are trusted from the cache.

### Check once and share

A middle way keeps the check: each process checks an import once, and all modules share the
result. I tried that too, on 2026-12-24, against trusting the cache without a look:

| Kernel time for imports, CPU seconds | Today | Shared | Trusted |
|---|---:|---:|---:|
| std | 0.83 | 0.38 | 0.22 |
| x86 | 9.5 | 2.8 | 2.1 |
| native | 4.0 | 1.0 | 0.5 |

These are medians of six runs from an empty cache, timed inside the program. The machine was busy: the
same build took between 73 and 93 s for x86. In quieter rounds the total fell from 70.6 to 66.1 s for
x86 and from 31.4 to 29.5 s for native. An earlier version that shared only terms went from 73.2 to 66.1 s
for x86. For std the total stayed within the noise. The cache was the same, byte for byte.

**So the cache needn't be trusted for this.** Checking each import once costs about 1% of the whole check.
In x86 only 9,009 of 376,649 terms are different, and checking those takes 0.2 s.

**Of the 17%** for x86, 12 were for not checking again. Sharing gets those except for about 1, though the
whole of it came out smaller in these rounds, at 6 to 10%. The other 5 are definitions that are loaded
and never opened. That is a matter of the loader and
has nothing to do with trust, but it only works once imports aren't checked again.

The request to the kernel is in `issues/kernel-takes-over-what-it-checked.md`. The loader follows once
that is there.

## 2. General lemmas instead of large proofs

**Built.** No statement changes, but the four theorems `decodes_arithmetic_alu_b8` to `b64`
are replaced by shared ones.

| | Before | After |
|---|---:|---:|
| native, kernel steps | 588.5M | **380.1M** |
| native, elaborator steps | 160.0M | 157.7M |
| x86, kernel steps | 1154.3M | 1095.7M |
| x86, elaborator steps | 780.8M | **668.3M** |

Counted at `95250b480`, where native had grown since the table of shares above. CPU time, from
the trial at `a21021ce8` with nearly the same proofs, in three rounds each: native 26.8 to 20.1 s, x86
93.6 to 80.5 s.

**Signs and sizes** (`std/data/bitvec/sresize.hthr`, new). Seven theorems about division
in `native/machine/divide.hthr` used `bv_decide` at 129 bits. Now they follow from lemmas for
every width, such as

```
magnitude(sresize(x, m)) = resize(magnitude(x), m)      // magnitude_sresize, n <= m
sign_bit(sresize(x, m)) = sign_bit(x)                   // sign_bit_sresize
resize(neg(x), n) = neg(resize(x, n))                   // resize_neg, n <= m
```

202 million kernel steps became 0.8 million. `dividing.hthr` had six more
such proofs, three for 8 bits and the same three for 16. They are gone, and
`shorter` holds for any width up to 32 without being given them.

**Packed fields** (`Proofs/Encode/Digits.hthr`, new). The bytes of the REX2, VEX and EVEX
prefixes hold several fields each, some of them inverted. Five theorems say that they can be
read back. One lemma does so for any list of fields, and a second one for inverted fields:

```
theorem reads(ds: Digits, i: Nat, ok: Fit(ds)): (pack(ds) / unit(ds, i)) % values(ds, i) == at(ds, i)
```

What is left to say for a byte is which fields it has. `evexP_reads`, `evexZ_reads`,
`vex3_reads`, `vvvv_reads` and `rex2_byte` took 21.8 million elaborator steps, and take
1.1 million now with all the lemmas they use. `evexP_reads` alone had 522,000 nodes.

**A fact that `ground` can't see.** `rex_rex2` needs that `n < 16` and `16 <= n`
contradict each other. But `n` is a call, which `ground` opens. Stated for any `n`,
it is one line:

```
theorem at_least(n, l: Nat, b: Bool, y: n < l, q: l <= n): b == true { by ground(y, q) }
```

`rex_rex2` went from 20.7 to 0.14 million elaborator steps, `regFits_rex` from 18.0 to
0.01 and `Fits::below` from 14.9 to 0.6. `PutsOperand::in_opcode`,
`Reads::maskField` and `Sound::carries` look alike. Proposal 3 finds the first without a lemma, and `at_least` is gone again.

**One proof for all operand sizes.** Leaving the size a variable makes the
arithmetic theorems 3.7 times cheaper and half as long. This reaches less far
than I hoped: only 200 of 995 cases in `Terms/Forms` are repetitions, so about 17%
of those files' steps in all, of which 10.7% are done.

**Costs.** `divide.hthr` is longer than before, and someone has to find such lemmas. The x86 proofs
are in the folder `by-hand` of `scripts/rattle-import`, so the next import keeps them.

## 3. `ground`: look before unfolding

**Built**, in part. x86 takes 620.6M elaborator steps instead of 668.3M. The kernel's steps are the same.

| | x86, elaborator steps |
|---|---:|
| Before | 668.3M |
| Try the claims with every call as an unknown first | 667.9M |
| A hole from around the call isn't one that stands for anything | 631.0M |
| `all_bytes` without writing out 256 cases, and `rex_rex2` without the lemma `at_least` | 620.6M |

**Calls as unknowns.** The attempt costs next to nothing: 688 failures in x86 took 14,000 steps together. It
gains little in x86 today, since proposal 2 had worked around the worst places. But those lemmas aren't needed any more:
`rex_rex2` without `at_least` took 20.7M steps, and takes 0.26M. With `f` a sum of eight `if`s, `f(x) < 5` and `5 <= f(x)`
took 666,000 steps, and take 1,800.

**The hole.** This was a mistake, and the largest gain. In `Allows(length = |s| a.length(by ground(f, s)), …)` the type of `s`
mentions an argument of `Allows` that isn't known yet. `ground` took this hole for one that stands for anything, proved
its goal, and filled the hole with `()`. The kernel would never accept that. But everything after it in this
pass was lost, and other calls of `ground` searched in vain: 7.1 of the 7.4M steps of `Allows::left`, and 10.3 of 10.9M of
`Row_tdcall`. Then the declaration was elaborated again, starting with its type, which worked.

**Independent cases: not built.** The proposal was to turn each `if` in a sum of several into a number that is
at most 1. In all of x86, claims about numbers that `ground` splits more than three times take 6.4M steps, 1%.
Some part of that is all there is to gain.

**What is left.** `ground` takes about 130M steps in x86. 17M of them are searches that fail, most of them
near the goal, before the whole context is tried. 45M are calls without any split, which only evaluate.

## 4. Words as numbers

**Built.** `bv_decide` is right for masks and bit tricks. But signs, sizes and extension are
claims about numbers, and there its proofs grow with the width. `omega` now knows
`neg`, `sign_bit`, `sresize`, `magnitude` and a word chosen by `Bool::select`, for every width
(`std/data/bitvec/sresize.hthr`, and through `std::word`). It also proves that two bits
are equal, as the numbers 0 and 1.

| | Before | After |
|---|---|---|
| `magnitude_sresize`, `sresize_signed`, `sign_bit_sresize` | lists of three to six facts, then `by omega` | `by omega` |
| All of `sresize.hthr`, elaborator and kernel steps (with one new lemma) | 375k, 184k | 490k, 285k |
| All of `divide.hthr` | 449k, 553k | 486k, 601k |
| `quotient_bound`, the largest that uses them in the division lemmas | 141k, 69k | 159k, 102k |
| All of std, x86 and native | | the same, within 0.1M steps |

So the gain is less to write and to know, not less work. It is small for the division lemmas, 5 lines fewer, since
proposal 2 had already shortened them. `sresize.hthr` lost 22. Finding the facts costs `omega` a little more than being
given them. New claims about signs need no lemma: `neg(neg(x)) = x` is `by omega`.

**The wrong "counterexample"** came from giving up. Each fact with an "or" makes two cases, and `omega` took them
all apart in turn, so seven make 128. At its limit of 64 it showed the numbers of an attempt that had left some of the "or"s
out. Now it tests the numbers on every "or". If they break one, its cases come next. If
they break none, the counterexample is real. An "or" that has nothing to do with the goal costs nothing any more:
with twelve of them, a goal that needs one took 96,600 kernel steps, and takes 2,500. At the limit, now 512 attempts,
`omega` says that it gave up. A claim that does need every combination takes about three times as long as before,
and none in the library does. `issues/omega-false-counterexample.md` has what is left.

## 5. The cache key

**Built.** `crates/k1-modules/README.md` says what it covers. Hashing 5 MB of sources takes
0.16 s when building, and nothing when checking.

The price is that every change to them empties the cache, even one that alters no
result. In the history that I have, 122 commits touch these crates, and 40 of them
changed the key by hand. So it is emptied about three times as often. Refilling it takes about
45 s for std, x86 and native on four cores. That seems a fair price for never again
seeing old results hide a mistake.

**Could it be finer?** Yes, but it helps less than it seems:

| After a change to | std | x86 | native |
|---|---:|---:|---:|
| `omega` (used by `ground` and `linarith` too) | 113 of 408 modules, 47% of the time | 42 of 637, 49% | 23 of 615, 76% |
| `ground` | 1, 0% | 36, 48% | 0 |
| `bv_decide` | 1, 7% | 7, 2% | 5, 46% |
| `ring`, `linarith`, `abel` | 24, 23% | 0 | 0 |

Each result would list the tactics that ran, successful or not, and is reused
only if their hashes are the same. The rest of the crates makes the key for all. The
generated helpers for arithmetic count as a tactic, since they are made even
where none is written.

But only 16 of the 122 commits touch nothing but tactics. The other 106 change
the elaborator, the kernel, the parser or the modules, and those decide every
result. And a tactic that a list forgets brings back the old mistake. So
only the simple key is built. The finer one would pay off if tactics were what people change most.

## Tried, and not worth it

- **Asking the kernel earlier.** The elaborator evaluates a term for 1,000 steps
  before it lets the kernel do it. With 300, std and x86 take 5% more elaborator and 3% more kernel
  steps, with 100 it's 11% and 5%.
- **Looking up the decoder's table by ranges** instead of one after the other: 4 to 5%
  fewer steps in `Terms/Forms`.
- **Computing the parts of a table row once for all opcodes**: no gain. Instructions
  with one opcode lose what those with 16 gain.

What remains in `Encode/Terms`, a sixth of x86, is evaluating a closed check for
each form of each instruction, once in the elaborator and once in the kernel. I
have no good proposal for it.

## What was decided

80. **Imports.** Yes, a module may take definitions from the cache without checking them
    again, but as a stopgap. It isn't needed: checking each import once in a process costs nearly
    as little, see proposal 1. It waits for the kernel.
81. **General lemmas.** Done, see proposal 2.
82. **`ground`.** Done, see proposal 3.
83. **Words.** Done, see proposal 4.
84. **Cache key.** Done: any change to the checker's sources empties the cache.
