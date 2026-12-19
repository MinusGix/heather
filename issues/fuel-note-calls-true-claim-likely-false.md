---
title: An out-of-fuel refl is reported as likely false whatever its truth
status: open
labels: [diagnostics,kernel,elaboration]
area: heather-in-heather
created: 2026-12-19
updated: 2026-12-19
---

A `refl` the kernel cannot decide within its fuel is reported as false. One of the x86 copy's Lean-computed vectors is:

```
theorem Sem_crossesLine_22(): Sem::crossesLine(4095, 0) = False { refl }
```

The Lean model reduces it to this value, and Heather's untrusted evaluator (`heather eval --type Bool`) agrees. The kernel runs out of fuel on it, because `%` on a literal runs a successor at a time ([[nat-divmod-literal-unary]]). The report reads:

> error[kernel/out-of-fuel]: the kernel rejected `Sem_crossesLine_22`: Deciding whether `crossesLine(4095, 0)` equals `False`, which differs at `crossesLine(4095, 0)` against `False`: the claim is likely false

All 192 results held back from `lib/_tests/x86/x86_sampled_general_tests.hthr` were printed this way, among them `AesRound`, `Polynomial::inverse` and `crc32c` at sampled arguments. Every one of them is a value Lean computed, and each one asked of the evaluator so far agrees.

## Why

`MismatchNotes::fuel_note` (`crates/elab/src/mismatch_notes.rs`) asks a budgeted oracle to convert the two sides once more. On `OutOfFuel` it spells the sides *as written* and takes their differing middle (`differing_middle`). It then says "likely false" whenever that middle is not empty on either side. But the written sides of a `refl` that the kernel did not accept at once always differ somewhere, and when the left is an unevaluated call they differ everywhere. So the test passes for nearly every out-of-fuel `refl`, true or false. The same holds for the checking-note branch, where two types are compared. `refusals.rs` explains the note as "where the claim is likely false is still worth saying", but nothing in it decides that the claim is likely false.

## What to do

Say "likely false" only on evidence: the sides differ at rigid heads, meaning two distinct constructors or literals, after the oracle's own reduction within its budget. Otherwise say that conversion ran out of fuel before the sides met, and name the call it was unfolding (`crossesLine(4095, 0)`). That is the place to look, and it fits what [[conversion-fuel-failure-says-where]] asks. A test needs a true claim that runs out of fuel and a false one: the refusal should assert the first is not called false, and the second still is when its heads are rigid.

## Done when

A true claim that runs out of fuel is not reported as likely false, and a claim whose sides reach distinct constructors still is.
