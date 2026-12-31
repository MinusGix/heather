---
title: omega exceeds the small kernel budget on a negated word comparison
status: open
labels: [k1,tactics,omega,performance]
area: tactics
created: 2026-12-31
updated: 2026-12-31
---

The standard library check `the_rest_of_std_in_the_small_kernel`
rejects `std::memory::heap::setup::word_stop` on clean master
`a5b58e56da8ca707242b1e9de450d85efbc35eea`. Its 5,000,000 step
limit catches one new unfinished declaration out of 16,770.
The same isolated test on clean master `1504c6b05abd0858fcf4ad6e2f9416cc0bda7788`
also found this single new failure. Reproduce on either revision with

```sh
scripts/test --isolate heather-k1-cli library the_rest_of_std_in_the_small_kernel
```

The original goal in `lib/std/memory/heap/setup.hthr` is

```heather
theorem word_stop(
    j, size: u64,
    small: size.to_nat() <= 512,
    off: ¬(j <= 512 - size),
): 512 < j.to_nat() + size.to_nat() {
    by omega
}
```

The arena kernel accepts this proof. In a wire export of the module
on `4b123f6cd` the reference checker exhausted even 100 million steps
on this declaration, both with the `a5b58e56d` checker and the branch checker.
The same two checkers used 109,490 and 109,478 steps respectively for

```heather
lt_of_not_le(512, j.to_nat() + size.to_nat(), λ room => off(by omega))
```

This version asks `omega` for the positive word order under a bound on
the natural sum. Compare the two certificates before changing the solver
or reduction. [[bv-omega-negated-word-order]] tracks the original support
for negated comparisons.

## Acceptance

The original one-line `by omega` proof replays within the existing limit.
Keep the library test and its unfinished list unchanged.
