---
title: Measure what omega costs as a goal grows
status: open
labels: [proofs,performance,arithmetic,testing]
area: tactics
created: 2026-08-27
updated: 2026-12-31
milestone: [tac-arith]
---

### A small example over words for the cost measurements

On 31 December, clean master `99090f71e715fc7d8db78a3b6ccf29738470d160`
failed `scripts/test -p heather-k1-cli --test library
the_rest_of_std_in_the_small_kernel -- --exact` (0 passed, 1 failed,
7 filtered out). Out of 16,770 declarations, `word_stop` in
[heap setup](../lib/std/memory/heap/setup.hthr) was the only addition
to the unfinished list. It asks `by omega` to turn a negated word
comparison with `512 - size` into a strict bound on the sum of two
natural numbers, given `size.to_nat() <= 512`. The adjacent `word_step`
uses the positive comparison. Compare the certificates and their replay
costs under the same five million step limit. This measures replay,
independently of the time spent finding the certificates.

Keep an eye on what one `omega` costs as a goal grows. Nobody measures these families today:

- a chain `n0 = n1 + 1, n1 = n2 + 1, …` with 64 equations (40 pass on 2026-12-24; the old checker needed 3.7 s
  for 64, mostly for a proof of 1.2 MB that should have been linear);
- many `/` and `%` in one goal;
- facts that have nothing to do with the goal: a proof with 30 of them in scope should cost about the same as one without;
- the same large unknown in many facts;
- word facts in a big context, where `omega` and `bv_decide` replaced proofs by hand that were several times cheaper.

They belong in `crates/k1-bench/src/lib.rs`, where `scripts/perf` shows the slope.

What helped before: use only the facts that share an unknown with the goal, and prove an arithmetic step
in a lemma of its own with only its hypotheses.

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-performance-telemetry.md`.

## From merged issues

- [[omega-certificate-long-equation-chains]]: The chain comes from 64 nested matches on a `Nat` around one `omega` that needs every equation. Aim: the proof grows in line with the chain, in size and in checking time.
- [[bv-omega-check-cost]]: The word cases were lemmas about packed fields: `times256(x)` as eight doublings, a line state `2^40 * n + 43758137392`, and one digit step that subtracts a constant if it fits. The two dearest causes were an `omega` that saw every fact in scope, and one `omega` for each `+` instead of one for the whole word.

## Log

- 2026-12-24: A case for facts that have nothing to do with the goal: `scripts/perf why search_from_cost` (`lib/std/cost/binary_search.hthr`). Seven calls of `omega` take 60 to 80 ms each, together about 80% of the declaration's time, for goals such as `2 * (more / 2) <= Succ(more)`. Each has only 18k to 31k steps, so the time isn't in the steps that are counted.
- 2026-12-24: `search_from_place` in the same file is a worse case: six calls of `omega` with 220 to 400 ms each, together 87% of its 2 s. The same goals alone take 3 to 13 ms. What I tried with one part of the context at a time: the induction hypothesis, a hypothesis about `nth(xs, i)`, `let half` and `let middle`, and an equation about `F.call(before, (xs[middle], key))`. None costs more than 35 ms alone, so it is the sum of them, or something about the arms of `match … generalizing`.
