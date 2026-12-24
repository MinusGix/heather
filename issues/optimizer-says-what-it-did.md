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

## Order

1. The rules that were used, with their places.
2. The missing facts sorted by what they would save, and one switch for the whole report. `--missing-facts` is a part of it then.
3. Rules on whole functions, in the same report from the first day on.
4. Collected over all programs of the race: which fact is missing most often?

## Done when

The report for the race's `lower_bound` and for the `take` of the heap names every rule that was used, and its first line under "would help" is one where the program gets faster if one proves the fact. An `A * B` with a proof that `A` is diagonal shows up under "did", and without the proof under "would help".

See also [[optimizer-rules-as-theorems]], [[linked-views]], and for the old report `git show legacy-final-2026-12:docs/native/performance-modeling-showcase.md` (§6.2).
