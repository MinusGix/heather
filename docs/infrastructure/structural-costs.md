# Why checking the library costs what it does

What makes `lib/std`, `lib/x86` and `lib/native` expensive to check, apart from
slow code in the checker, and five proposals. Nothing here is built. The
question behind each one was whether the work should exist at all.

Measured on 2026-12-24 at `a21021ce8`, on a cloud machine with four cores and no
instruction counter. **Steps** are those of the elaborator and of the kernel. They
hardly vary. **CPU seconds** are averages of three rounds in turns, from an empty
cache, and vary by about 10%. What was sped up before is in
[the report on the check-speed branch](../../perf/2026-12-check-speed.md).

## In short

| | Proposal | Measured gain | What it needs |
|---|---|---|---|
| 1 | Don't check imports again, and load definitions only when they are opened | x86 −17% CPU time, std −12%, native −12% | a decision about trust, a small change in the fast kernel, one in the loader |
| 2 | Replace a few dozen proofs by general lemmas | native −62% kernel steps, −25% CPU time; x86 −13% elaborator steps, −14% CPU time | already written, as a [patch](structural-costs-proofs.patch) |
| 3 | `ground`: try without unfolding first, and don't multiply independent cases | not built. `ground` is 26% of x86 | a change to the tactic |
| 4 | Let `omega` know signs, sizes and extension of words | not built. It shortens the lemmas of 2 and avoids proofs per bit | lemmas in `std` |
| 5 | Compute the cache key from the sources | no time. Rules out a kind of mistake | a build script, later a list of tactics for each result |

I'd start with 2 and 5, then 1. Proposals 1 and 2 were not measured together. I
expect most of both gains to add up, since they concern different work.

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

`scripts/perf` has a program for `bv_decide`, but it proves `x + y == y + x`, which
costs the same at every width. So it doesn't show this growth. `neg` or
`magnitude` would.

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

A middle way keeps the check: one kernel for each process that checks every
import once. For x86 the checks took 13 s in all while other programs ran, and 0.2 s
if each declaration counts once. But threads would have to
share it, which is a larger change to the kernel.

## 2. General lemmas instead of large proofs

With the [patch](structural-costs-proofs.patch) all of std, x86 and native check
with `--deny-axioms` at `a21021ce8`. It also applies to master `315292cbb`, but wasn't
checked there. No statement changes, but
the four theorems `decodes_arithmetic_alu_b8` to `b64` are replaced by shared
ones. The full test suite hasn't run on it.

| | Before | After |
|---|---:|---:|
| native, kernel steps | 323.4M | **122.1M** |
| native, CPU seconds | 26.8 | 20.1 |
| x86, elaborator steps | 780.8M | 676.0M |
| x86, kernel steps | 1154.3M | 1099.6M |
| x86, CPU seconds | 93.6 | 80.5 |

**Division** (`native/machine/divide.hthr`). Seven theorems used `bv_decide` at 129 bits.
Now they follow from lemmas for every width, such as

```
magnitude(sresize(x, m)) = resize(magnitude(x), m)      // size_of_long, n <= m
sign_bit(sresize(x, m)) = sign_bit(x)                   // longer_sign
```

202 million kernel steps became 0.8 million. The file grew from 271 to 544 lines.
Four theorems in `dividing.hthr` become one line each with the same lemmas. That was
tried, but it isn't in the patch.

**Packed fields** (`Proofs/Encode/Digits.hthr`, new). `evexP_reads` says that fields
packed into a byte can be read back. One lemma says so for any list of fields:

```
theorem reads(ds: Digits, i: Nat, ok: Fit(ds)): (pack(ds) / unit(ds, i)) % values(ds, i) == at(ds, i)
```

With it, the theorem has 2,400 nodes instead of 522,000 and takes 0.6 million elaborator
steps instead of 13.7 million, its small lemmas included. `evexZ_reads` works the same way.
`vex3_reads` and `rex2_byte` probably do.

**A fact that `ground` can't see.** `rex_rex2` needs that `n < 16` and `16 <= n`
contradict each other. But `n` is a call, which `ground` opens. Stated for any `n`,
it is one line:

```
theorem at_least(n, l: Nat, b: Bool, y: n < l, q: l <= n): b == true { by ground(y, q) }
```

`rex_rex2` went from 20.7 to 0.14 million elaborator steps, `regFits_rex` from 18.0 to
0.01 and `Fits::below` from 14.9 to 0.6. `PutsOperand::in_opcode`,
`Reads::maskField` and `Sound::carries` look alike, but weren't tried.

**One proof for all operand sizes.** Leaving the size a variable makes the
arithmetic theorems 3.7 times cheaper and half as long. This reaches less far
than I hoped: only 200 of 995 cases in `Terms/Forms` are repetitions, so about 17%
of those files' steps in all, of which the patch has 10.7%.

**Costs.** More lines in `divide.hthr`, and someone has to find such lemmas. The x86 files are
written by `scripts/rattle-import`, so the new proofs belong in its folder `by-hand`,
which has nothing for `Terms/Forms` yet. The importer wasn't run with them.

## 3. `ground`: look before unfolding

`ground` is 26% of x86. Proposal 2 works around two of its habits, one proof at a time.
Better if the tactic didn't have them:

- **First try with calls as unknowns**, using only logic and linear arithmetic, and
  unfold and split only if that fails. That should make `at_least` above needless.
- **Don't multiply independent cases.** In `if b0 {1} else {0} + if b1 {2} else {0} + …`,
  it tries all combinations. Each `if` could become a number that is at most 1. For
  eight of them the same claim then takes 54,000 elaborator steps instead of
  460,000, and grows nearly linearly.

**Costs.** Neither was built. The first adds a failed attempt to each call that does need
unfolding, so it has to be cheap. Any change in the order of the search alters
proofs all over x86. Some would break, and would need a hand. Limits on the
search are no replacement: on the check-speed branch other limits were just luck.

## 4. Words as numbers

`bv_decide` is right for masks and bit tricks. But signs, sizes and extension are
claims about numbers, and there its proofs grow with the width. `omega` knows
`+ - * / %`, shifts, `&`, `|` and `resize` on words
(`std/data/bitvec/facts.hthr`). It lacks `neg`, `sign_bit`, `sresize`,
`magnitude` and a word chosen by `select`.

Most of the lemmas for division are "list these facts, then `by omega`". So
adding the facts should shorten them much, and most such claims would need no
lemma at all. `longer_sign`, `size_of_long` and the value of `sresize` belong in
`std` in any case. The last one is proved in x86 already, and now again in native.

**Costs.** Each fact with an "or" gives `omega` cases to split, and seven of
them at once led it to a wrong "counterexample" in one proof. That should be
understood first. I'd also rather not make `bv_decide` prove all bits in one step: it is
much more work, and only shifts and carries would gain.

## 5. The cache key

**What would it cost to compute it?** Almost nothing while running or building. The
sources that decide a result are the crates `k1`, `k1-arena`, `k1-omega`, `k1-derive`,
`k1-tactics`, `sat`, `syntax-v2`, `elab-v2-arena` and `k1-modules`, 2.3 MB. A build script
hashes them in about 7 ms.

The price is that every change to them empties the cache, even one that alters no
result. In the history that I have, 122 commits touch these crates, and 40 of them
change the key by hand. So it would be emptied three times as often. Refilling it takes about
45 s for std, x86 and native on four cores. That seems a fair price for never again
seeing old results hide a mistake. Hashing the sources without comments and
blank lines would avoid some of it.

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
result. And a tactic that a list forgets brings back the old mistake. So I'd do
the simple key now, and the finer one only if tactics are what people change most.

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

## Questions for Minus

80. **Imports.** May a module take definitions from the cache without checking them again,
    as it does with theorems? *I'd say yes.* `heather replay` would still check everything.
81. **The patch.** Should it go in, division and the x86 proofs both? *Yes, division first*,
    since the x86 part has to go through the importer.
82. **`ground`.** May its search change if a few proofs in x86 then need a hand?
    *Yes, but only after 81*, so that the gain is measured on what is left.
83. **Words.** Should the new facts and lemmas go into `std/data/bitvec` now, or wait
    for the spelling pass over `lib/`? *I'd wait, and keep them in native until then.*
84. **Cache key.** Is it fine that any change to the crates above empties the cache,
    about 45 s each time? *I'd say yes.*
