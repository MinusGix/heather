---
title: Let the optimizer say what it did, and which proof would help most
status: open
labels: [native, optimizer, tooling, design, lost-in-cutover]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
milestone: [nc-optimizer]
---

Minus, 2026-12-24:

> We do want to bring back the "reporting optimizer" rough idea we had in the legacy implementation, where it would show the steps the optimizer takes, and we considered and somewhat implemented a thing where it would say if it failed to get a proof that would be good.

It matters more with [rules on whole functions](matrices-with-a-known-shape.md): if `A * B` could be the cheap product for a diagonal matrix and isn't, nothing in the program shows it.

## What there is today

`heather build --report` prints the steps, and the missing facts after them ([compiler-design](../docs/native/compiler-design.md#what-the-optimizer-says)). It took the place of `--missing-facts`.

```text
lower_bound
  did
    lower_bound.hthr:9:22: `(hi - lo) / 2` is `(hi - lo) >> 1` by the rule `Native::Optimize::Standard::div_power`
  would help
    no fact that a rule asks for is missing
```

- **Built:** point 1 of the order below, and of point 2 the switch. For the open question there, the graph remembers: it has a list of the uses, beside the classes.
- **Not built:** the largest gain first, marks that did nothing, rules on whole functions, and the collection over all programs.
- **It can say too little.** It starts each label and each round with nothing known, and the optimizer knows more there.

## What the old compiler had

`--explain-optimizer=all`, for `rh_get_or` of the hash table (shortened):

```text
pass impact (zen3, misp=50%, measured on emitted x86-64 bytes):
  stage                   bytes  insns   uops spills   jcc   crit  exp@misp  delta vs prev
  unoptimized               421    106    108      8    11     15     89.50  (baseline)
  replay rules              387     96     98      8    10     15     81.34  -34 B, -10 uops, -1 jcc, -8.16 exp-misp cyc
  short jumps (final)       336     96     98      8    10     15     81.34  -51 B

blocked by missing proof (top 8 of 15, ranked by zen3 impact):
  rt   lp   est cyc  kind            expression                       blocked rules / hint
  r0   L1      60.0  unpruned_branch t80 = t60 < t55                  prune_branch   <-- meta[slot]
  r0   L1      60.0  unpruned_branch t92 = (t60 << 1) < t57           prune_branch   <-- kv[2*slot]
```

This showed which three tests in the inner loop held the table back. Two things were weak: `t80` says nothing to whoever wrote the source, and the step from "this test stays" to "this is the theorem to prove" was left to the reader.

`heather obj mine-rules` collected such lines over many programs and looked for the rule that was missing most often.

## What we want

One report for a function, in the words of its source, with three parts:

1. **The steps.** Each one with its place, before and after, and the theorem that allows it.
2. **What would help,** the largest gain first. The fact is written as a proposition that one can prove, with the ways to hand it over: a precondition, `Native::proved(h)`, a `rule theorem`. This includes rules on whole functions.
3. **What was asked for and did nothing,** such as a mark `Native::unguessable` where a jump stays all the same.

It could look like this (a sketch, not built):

```text
smooth: 41 operations in a round, 23 after the optimizer

  did
    image.hthr:12:20  `k * 32 + j` goes up by 32 in each round      saves a product in the inner loop
    image.hthr:14:9   `(b >> 9) >> 6` is `b >> 15`                  by Standard::shifts

  would help
    image.hthr:9:13   `D * A` as `D.scale_rows(A)`, n * p products and not n * n * p
                      by Matrix::mul_diagonal, if this is known: `D.is_diagonal`
    image.hthr:15:17  the test `i < len(xs)` in each round
                      if this is known: `n <= len(xs)`
```

- **The order needs a cost.** At first that is the number of operations, times the depth of the loop. Later it is the model of a processor ([several cost models](../docs/library/cost-design.md#several-cost-models)). An estimate says "about".
- **Normal builds don't pay for it,** and print nothing of it.
- **It is data first.** `lib/native/optimize/missing.hthr` is a function on code, so an example can state what it says. The steps should be like that too. Then a test can say "this program uses that rule", and an editor can show the report beside the source.
- **Which rule was used** is known while the graph is searched, but not in the finished code. Either the graph remembers why two forms are equal, or the report runs the search once more.

## Short by default, and more when asked

Minus, 2026-12-24:

> We ideally want something compact as the standard, with ability to extract more information in detail (and JSON output? or something) with extra flags. Because partially report is to notice where things falter and where they succeed.

| | Prints |
| --- | --- |
| `heather build --report` | One line for each function: operations in its dearest round before and after, what saved most, what is left. After that at most three things that would help, over all functions, the largest gain first |
| `heather build --report NAME` | All about one function, loop by loop: each step with its place and its rule, each test that is gone and why it always holds, what stays in the round, what would help, and what the machine stage did (instructions, moves to the stack) |
| `heather build --report --json` | The same as the long form for every function, for scripts and the editor. `heather check --json` is the model |

The short form, as a sketch. The numbers of `lower_bound` are [measured](../lib/native/examples/optimized.hthr), the others are left open:

```text
               a round     what saved most                       what is left in a round
lower_bound    9 → 7       `hi <= n` always holds (line 8)       1 load, 2 tests
utf8_valid     … → …       nothing                               … tests `i + k < n`
base64         … → …       `v4 * 3` steps along                  4 loads, 4 stores

would help most
  (place)   (fact, and what it would save)
```

## What comes first

Minus, 2026-12-24: "Saying everything that helped would get verbose as we add more and more arcane rules, hmm, dunno if we have a sane way to prioritize that doesn't require a cost model on everything. [...] Once we have some form of half decent cost model we can run it once on the obvious theorems maybe?"

**There is one already, a rough one:** `usual_price` in [price.hthr](../lib/native/optimize/price.hthr), by which the optimizer chooses. A sum is 1, a product 3, a load 4, a division 25. So:

- **Each rule has a gain, computed once,** when it is registered: the price of its left side less that of its right side. `v * 4` as `v << 2` saves 2, `x / 10` as a product and a shift about 20.
- **A step has the gain of its rule, times the rounds.** Nobody knows how often a loop runs, so the depth of the loop decides first, and then the gain.
- **What would help has a gain too,** in the same way: the rule's, or a whole test that goes.
- The short form prints the best one and "and 14 smaller". So a hundred arcane rules don't make it longer.

**Where it is wrong:** a price is a guess about one operation. It doesn't know that two of them run side by side, or that a load is far away. So the report says "about", and never "faster". Two things keep the guess honest: the race measures the programs, so a list of "gain that was promised" and "cycles that were saved" for its 27 programs shows
where the prices lie. And when [the model of a processor](../docs/library/cost-design.md#several-cost-models) is there, it takes the place of `usual_price` for both.

## What it says today, on 25 programs of the race

Run on `claude/next` b4077b57c with `--report`. The whole output is at the end. It falls short in both directions:

- **It is silent where the optimizer succeeded.** For 18 of the 25 it says "nothing that a rule or a loop asks for". But in `lower_bound` the test `hi <= n` is gone from the machine code, because the optimizer finds that it holds in every round. That is its best step there, and the report has only the division by 2.
  In `insertion_sort` the test `j <= i` is gone, and the report says "nothing". A test that is gone should be the first thing it says, with the fact that decided it.
- **It is silent where we are slow.** `utf8_valid` takes 1.5 times as long as gcc's code and `quicksort` 1.2 times ([results](../bench/results/README.md)). For both it says that nothing was done and nothing would help. So it needs a part about what is left in the round, also where no rule is waiting.
- **Some of what "would help" can't help.** `levenshtein` gets four lines of 200 characters. Two say that a minimum would be simpler if `a < b` were known, and two if `a < b` were known to be false. Both can't be, and which one it is depends on the data. For `base64` it wants `xs[v8] <= 3`, which is false for most inputs.
  A fact and its opposite in the same report should both go. A fact about what is in a buffer goes to the long form, and there to the end.
- **Long expressions need a limit.** `_[_]` in the middle of 200 characters helps nobody. The name in the source and the place are enough.

## Order

1. The rules that were used, with their places.
2. The missing facts sorted by what they would save, and one switch for the whole report. `--missing-facts` is a part of it then.
3. Rules on whole functions, in the same report from the first day on.
4. Collected over all programs of the race: which fact is missing most often?

## Done when

The report for the race's `lower_bound` and for the `take` of the heap names every rule that was used, and its first line under "would help" is one where the program gets faster if one proves the fact. An `A * B` with a proof that `A` is diagonal shows up under "did", and without the proof under "would help".

See also [[optimizer-rules-as-theorems]], [[linked-views]], and for the old report `git show legacy-final-2026-12:docs/native/performance-modeling-showcase.md` (§6.2).

<details><summary>The report for 25 programs of the race, 24 December 2026</summary>

```text
base64
  did
    base64.hthr:17:34: `(((_[_] & 3) << 4) | (xs[(_ + _)] >> 4)) & 63` is `((_[_] & 3) << 4) | (xs[(_ + _)] >> 4)` by the rule `Standard::and_low`
    base64.hthr:18:34: `(((_[_] & 15) << 2) | (xs[(_ + _)] >> 6)) & 63` is `((_[_] & 15) << 2) | (xs[(_ + _)] >> 6)` by the rule `Standard::and_low`
    `v4 * 3` goes from one round to the next, with a sum in each
    `v4 * 4` is `v4 << 2` by the rule `Standard::mul_power`
  would help
    base64.hthr:17:36: `xs[v8] & 3` is `xs[v8]` by the rule `Standard::and_low`, if this is known: `xs[v8] <= 3`
    base64.hthr:18:36: `xs[(v8 + 1)] & 15` is `xs[(v8 + 1)]` by the rule `Standard::and_low`, if this is known: `xs[(v8 + 1)] <= 15`
    base64.hthr:19:34: `xs[(v8 + 2)] & 63` is `xs[(v8 + 2)]` by the rule `Standard::and_low`, if this is known: `xs[(v8 + 2)] <= 63`
bubble_pass
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
checksum
  did
    `16 <= len(xs)` is computed once, before the loop
    `len(xs) - 16` is computed once, before the loop
  would help
    no fact that a rule asks for is missing
copy_bytes
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
copy
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
count_bits
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
crc32
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
dot
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
find_byte
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
fnv1a
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
hash_probe
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
heapsort
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
insertion_sort
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
levenshtein
  did
    nothing that a rule or a loop asks for
  would help
    `if (((if (_ < _) { _[_] } else { v24 }) + 1) < (v23 + !_)) { ((if (_[_] < v24) { v22[(_ + _)] } else { v24 }) + 1) } else { (v23 + !(_ == _)) }` is `(if (_[_] < v24) { v22[(_ + _)] } else { v24 }) + 1` by the rule `Stored`, if this is known: `((if (_ < _) { _[_] } else { v24 }) + 1) < (v23 + !_)`
    `if (((if (_ < _) { _[_] } else { v24 }) + 1) < (v23 + !_)) { ((if (_[_] < v24) { v22[(_ + _)] } else { v24 }) + 1) } else { (v23 + !(_ == _)) }` is `v23 + !(_ == _)` by the rule `Stored`, if this is known: `!(((if (_ < _) { _[_] } else { v24 }) + 1) < (v23 + !_))`
    `if (v22[(v25 + 1)] < v24) { v22[(v25 + 1)] } else { v24 }` is `v22[(v25 + 1)]` by the rule `Stored`, if this is known: `v22[(v25 + 1)] < v24`
    `if (v22[(v25 + 1)] < v24) { v22[(v25 + 1)] } else { v24 }` is `v24` by the rule `Stored`, if this is known: `!(v22[(v25 + 1)] < v24)`
lower_bound
  did
    lower_bound.hthr:9:22: `(hi - lo) / 2` is `(hi - lo) >> 1` by the rule `Standard::div_power`
  would help
    no fact that a rule asks for is missing
matmul_32
  did
    `(v15 * 32) + v10` goes from one round to the next, with a sum in each
    `v5 * 32` is `v5 << 5` by the rule `Standard::mul_power`
    `v5 * 32` is computed once, before the loop
  would help
    no fact that a rule asks for is missing
merge
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
parse_decimal
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
prefix_sums
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
quicksort
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
reverse
  did
    reverse.hthr:7:14: `n / 2` is `n >> 1` by the rule `Standard::div_power`
    reverse.hthr:9:19: `n - 1` is computed once, before the loop
  would help
    no fact that a rule asks for is missing
sha256_block
  did
    sha256_block.hthr:34:17: `state[1]` doesn't need the stores before it
    sha256_block.hthr:35:17: `state[2]` doesn't need the stores before it
    sha256_block.hthr:36:17: `state[3]` doesn't need the stores before it
    sha256_block.hthr:37:17: `state[4]` doesn't need the stores before it
    sha256_block.hthr:38:17: `state[5]` doesn't need the stores before it
    sha256_block.hthr:39:17: `state[6]` doesn't need the stores before it
    sha256_block.hthr:40:17: `state[7]` doesn't need the stores before it
    `(v23 & v24) ⊕ (v23 & v25)` is `v23 & (v24 ⊕ v25)` by the rule `Standard::and_shared`
    `(v27 & v28) ⊕ (~(v27) & v29)` is `v29 ⊕ (v27 & (v28 ⊕ v29))` by the rule `Standard::mixed`
  would help
    no fact that a rule asks for is missing
sieve
  did
    sieve.hthr:11:32: `n - j` is computed once, before the loop
    the loop has 1 round, which is written out
  would help
    no fact that a rule asks for is missing
sum
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
utf8_valid
  did
    nothing that a rule or a loop asks for
  would help
    no fact that a rule asks for is missing
```

</details>
