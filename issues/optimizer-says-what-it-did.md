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

The three forms below are built ([compiler-design](../docs/native/compiler-design.md#what-the-optimizer-says)): `--report`, `--report=NAME` and `--report --json`. The name comes after a `=`, since `--report sum` could also mean a file. The short form for the race is [at the end](#the-short-form-for-the-race).

- **Built:** the steps with places, rules and gains; tests that always hold; what is left in a round; what would help, with the largest gain first; marks that did nothing; `scripts/race --report` for all programs.
- **The gain is that of the use, not of the rule.** `x % 10` brings a division, so it saves nothing, and what replaces the division saves 20. What is computed from constants costs nothing. Below 5 cycles the report promises nothing, since that didn't show on the clock.
- **A loop with lanes** says `the loop takes 16 words in a round`. Why another loop has none, only the reader can say ([the border](../docs/native/vectors-in-the-source.md)).
- **Not built:** what the machine stage did (instructions, moves to the stack); rules on whole functions; that a computation moved into the arm that needs it, so `kruskal_lists` goes from 21 to 17 and the report says "nothing".
- **Promised and measured:** [a page](../bench/results/gains.md) from `scripts/race --gains`, with each rule off and on. On Minus's worry that a guess is wrong compared to realistic results: the prices are right about what is dear, promise too much for cheap operations that run side by side, and don't see that a simpler test saves instructions. One rule, `add_add`, makes `heapsort` slower ([[optimizer-places-in-a-heap]]).
- **What it has found so far, and is done:** `partition` in `quicksort` tested `lo <= i` and `i <= j` in each round, though both always hold, and `checksum` tested `16 <= len(xs)`, which is the same in all. `quicksort` went from 156 to 117 instructions for a word.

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
| `heather build --report=NAME` | All about one function, loop by loop: each step with its place and its rule, each test that is gone and why it always holds, what stays in the round, what would help, and what the machine stage did (instructions, moves to the stack) |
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

## Order

1. The rules that were used, with their places.
2. The missing facts sorted by what they would save, and one switch for the whole report. `--missing-facts` is a part of it then.
3. Rules on whole functions, in the same report from the first day on.
4. Collected over all programs of the race: which fact is missing most often?

## Done when

The report for the race's `lower_bound` and for the `take` of the heap names every rule that was used, and its first line under "would help" is one where the program gets faster if one proves the fact. An `A * B` with a proof that `A` is diagonal shows up under "did", and without the proof under "would help".

See also [[optimizer-rules-as-theorems]], [[linked-views]], and for the old report `git show legacy-final-2026-12:docs/native/performance-modeling-showcase.md` (§6.2).

## The short form for the race

`scripts/race --report`, 24 December 2026:

```text
                  a round          what saved most                                                                         left in a round
sum               5 → 5            nothing                                                                                 1 load, 1 test
checksum          4 → 4            `(16 <= len(xs)) && (v6 <= (le…` has a jump for each part, and 3 smaller                1 load, 1 test
dot               8 → 8            nothing                                                                                 2 loads, 1 test
prefix_sums       5 → 5            nothing                                                                                 1 load, 1 store, 1 test
copy_bytes        4 → 4            nothing                                                                                 1 load, 1 store, 1 test
copy              0 → 0, no loop   nothing                                                                                 no load, store or test
reverse           8 → 7            `n - 1` is computed once, before the loop (line 9), and 1 smaller                       2 loads, 2 stores, 1 test
find_byte         5 → 4            nothing                                                                                 1 load, 2 tests
find_in_lanes     10 → 4           `(64 <= n) && (v4 <= (n - 64))` has a jump for each part, and 4 smaller                 1 load, 2 tests
count_bits        5 → 5            nothing                                                                                 1 load, 1 test
fnv1a             6 → 6            nothing                                                                                 1 load, 1 test
crc32             9 → 9            nothing                                                                                 2 loads, 1 test
sha256_block      30 → 23          `s[7]` doesn't need the stores before it (line 40), and 3 smaller                       4 loads, 1 store, 1 test
lower_bound       9 → 7            `(hi - lo) / 2` is `(hi - lo) >> 1` (line 9), and 1 smaller                             1 load, 2 tests
hash_probe        11 → 7           `((v10 < mask) && !(_[_] == ke…` has a jump for each part                               1 load, 3 tests
parse_decimal     17 → 11          `(total < 1844674407370955161)…` has a jump for each part (line 8), and 1 smaller       1 load, 5 tests
utf8_valid        39 → 33          `((((_ == _) && (_ == _)) && (…` has a jump for each part, and 1 smaller                4 loads, 15 tests
base64            36 → 34          `i * 3` goes from one round to the next, with a sum in each (line 13), and 3 smaller    7 loads, 4 stores, 1 test
bubble_pass       7 → 7            nothing                                                                                 2 loads, 2 stores, 2 tests
insertion_sort    9 → 5            `j <= i` always holds (line 10)                                                         1 load, 1 store, 2 tests
quicksort         1 → 1, no loop   nothing                                                                                 1 test
heapsort          8 → 6            `m <= n` always holds (line 62)                                                         2 loads, 2 stores, 1 test
kruskal_lists     21 → 17          nothing                                                                                 3 loads, 2 stores, 6 tests
merge             9 → 8            `(v9 < len(ys)) && (v5 <= len(…` has a jump for each part, and 2 smaller                2 loads, 1 store, 3 tests
sieve             6 → 3            `n - j` is computed once, before the loop (line 11), and 3 smaller                      1 store, 1 test
matmul_32         10 → 8           `(v15 * 32) + v10` goes from one round to the next, with a sum in each, and 4 smaller   2 loads, 1 test
levenshtein       10 → 14          `((if (_[_] < v22) { v20[(_ + …` chooses between two words, and there…, and 2 smaller   2 loads, 1 store, 1 test
add_big_to        10 → 12          `t < s` chooses between two words, and there is no jump (line 27), and 3 smaller        2 loads, 1 store, 1 test
copy_over         0 → 0, no loop   nothing                                                                                 no load, store or test
partition         12 → 8           `i <= j` always holds (line 13), and 1 smaller                                          2 loads, 2 stores, 2 tests
quicksort::sort   6 → 5, no loop   `lo <= m && m < hi` has a jump for each part (line 38)                                  4 tests
heapsort::sink    19 → 15          `2 * v4` is `v4 << 1`, and 3 smaller                                                    4 loads, 2 stores, 6 tests
kruskal::sink     19 → 15          `2 * i.toNat()` is `v4 << 1` (line 34), and 3 smaller                                   4 loads, 2 stores, 6 tests
kruskal::sort     8 → 6            `m <= n` always holds (line 61)                                                         2 loads, 2 stores, 1 test
root              12 → 9           `(v3[at].as_u64() < n) && !(_[…` has a jump for each part, and 1 smaller                2 loads, 1 store, 4 tests

would help most
  src/parse_decimal.hthr:8:40: `total < 1844674407370955161` is tested, which isn't needed if its answer is known
    saves about 2 cycles in each round
  utf8_valid: `4 <= (n - i)` is tested, which isn't needed if its answer is known
    saves about 2 cycles in each round
  src/insertion_sort.hthr:14:12: `j < n` is tested, which isn't needed if its answer is known
    saves about 2 cycles in each round

`--report=sum` says all about one function, and `--report --json` all about each.
```
