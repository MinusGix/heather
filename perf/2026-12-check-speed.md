# Checking the library from an empty cache: December 2026

What the branch `claude/check-speed` changed, what didn't help, and what is
largest now. Master is `09ab7cb8b` and the branch
`8d3d3284f`, before it was merged with the new notation, unless a number says
otherwise.

## How it was measured

On a cloud machine with four cores that has no instruction counter. So
instructions are those that `valgrind --tool=cachegrind` counts, over the whole
process with all of its threads. A few percent of noise remain, since threads
that finish in another order load imports at other times. That can make a
declaration start again: `derivative.hthr` alone varies by up to 17%.

## What was gained

From an empty cache, in billions of instructions:

| Part | Master | Branch | |
|---|---:|---:|---:|
| `lib/std` | 116.2 | 97.1 | −16% |
| `lib/x86`, with what it uses of `lib/std` cached | still being counted | | |

Both together took 170.6 and 164.3 s of CPU time on master, and 131.0 and
133.8 s on the branch (`fc97f26fb`, two rounds in turns): about 21% less.

One file checked again after an edit, with its imports in the cache, in
billions of instructions:

| File | Master | Branch | |
|---|---:|---:|---:|
| x86 `Proofs/Encode/Head` | 68.3 | 55.2 | −19% |
| x86 `Proofs/Encode/Complete` | 51.1 | 45.7 | −11% |
| x86 `Proofs/Encode/Parsed` | 17.5 | 14.4 | −18% |
| x86 `Proofs/Encode/RoundTrip` | 16.5 | 10.2 | −38% |
| x86 `Proofs/Encode/Terms/Lines/Map6` | 12.6 | 7.8 | −38% |
| x86 `Proofs/Encode/PutsVector` | 9.6 | 6.3 | −34% |
| x86 `Proofs/Encode/GetsRow` | 9.1 | 5.8 | −36% |
| x86 `Thread/Machine/Turn` | 8.5 | 4.9 | −43% |
| `std/analysis/calculus/derivative` | 5.4 | 2.9 | −46% |
| `std/sys/machine/path` | 2.4 | 1.6 | −30% |
| `std/num/nat` | 1.3 | 1.1 | −10% |
| **Together** | **202.3** | **156.0** | **−23%** |

What each change did is in its commit message. The largest ones:

- **The names of a module are hashed once**, first for each module and then for
  all of its importers. This is most of what an edit gains.
- **A call puts its arguments into a type, and into a function, all at once.**
- **`omega`** leaves out steps that hold by computation, writes out each
  variable once, and keeps its rows as sorted lists.
- **`ground`** doesn't search again where it found no equation, as long as
  nothing new is known.
- **A declaration with tactics starts once**, if its source shows the tactic.

Only two changes alter what is stored: equal terms now have equal IDs from the
first one on, and `omega`'s proofs are shorter. The others leave the cache byte
for byte the same, but for its key.

## After the merge with the new notation

The first two steps of the notation change how calls are elaborated too. So
`07b74c2b3`, the merge, was compared with master at `0fc2fbb88` on the same
library. These are steps, not instructions, for `std` and `x86` from an empty
cache:

| Steps, in millions | Master | Branch | |
|---|---:|---:|---:|
| Elaborator | 948.7 | 846.7 | −10.7% |
| Kernel | 1222.1 | 1215.7 | −0.5% |

612 declarations take more steps than on master, 0.9 million together, and
24,614 take fewer, 104.4 million together. Steps leave out part of the gain,
such as hashing names only once.

`std`, `x86`, `native` and `k1` check from an empty cache. The full
`scripts/test` says:

| Commit | |
|---|---|
| `a21021ce8`, with all of master `15af37c6c` | 1114 passed, 0 failed, 26 ignored |
| `11350899d`, with the first step of the notation | 1113 passed, 0 failed, 26 ignored |
| `8d3d3284f`, before | 1110 passed, 7 failed, 19 ignored |

The seven failures are the tests that need GCC 14.2.0, which master now ignores.

## What didn't help

- **Letting `ground`'s full search go on from the near one.** Turning the near
  search into the full one in place cost 0.1% more steps. Only 76 of 6,331
  calls fail near the goal, and 65 of those at a single leaf. The full search
  already gets back what the near one proved.
- **Other limits for the near search.** 60 splits instead of 150 took 2% fewer
  steps, but 80 took 5% more and 20 broke a proof. That is luck, so it stays.
- **Taking statements that are already equations or orders as they are**
  broke a proof in `Encode/Feed.hthr`, and `learn` evaluates them again anyway.
- **One ID for each universe and list of universes**: 0.3% fewer steps, but as
  many instructions.
- **`Arena::head_args` without an allocation** wasn't tried. With all it calls
  it is 2% of a cold check, spread over many callers.

## What is largest now

Shares of a cold check of x86, sampled just before the last two changes:

| Part | Share |
|---|---:|
| The kernel | 43% |
| of that, checking imported declarations again in each module | 10% |
| `ground` | 28% |
| of that, arithmetic | 8% |
| The rest of the elaborator | 20% |
| Everything else: loading, planning, writing the cache | 9% |

`Arena::walk` was 8.8% by itself at the start and is 3.5% now. One theorem
stands out: `Head::evexP_reads` takes about 4% of the work in x86.

## Ideas for the kernel

Nothing here was tried, and `crates/k1` and `crates/k1-arena` are untouched.

- **Imports.** `add_checked` checks an imported declaration again in every
  module that uses it: 7% of a cold check, and decoding it another 3%. Checking
  it once per process would save most of that, but it changes what an importer
  relies on, so it is a decision about trust first.
- **Tables that grow.** 3% of a cold check is hash tables of the kernel growing,
  mostly from `Checker::spell_in`, `Checker::delay` and `Values::extend`. Keeping
  a table's space for the next declaration would avoid it.
- **SHA-256** is still 7% of checking a file again. The version for processors
  with SHA instructions (`bccbbe630`) needs `unsafe`, which the crate forbids.
- **Allocation** is 12 to 17% of the time, spread thinly. Another allocator would
  be a new dependency.

## Left over

`issues/declarations-restart-for-imports.md` is untouched. It is now the main
reason why two runs differ. `issues/proofs-with-tactics-start-twice.md` lists
the declarations that still start twice.
