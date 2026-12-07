---
title: lift_obj_mode1_meets_the_owned_fn fails on master: bv_decide request budget / refusal wording in the negative control
status: open
labels: [tests,tactics,native]
area: tactics
created: 2026-12-07
updated: 2026-12-07
---

`scripts/test -p heather-cli --test native_lift_obj lift_obj_mode1_meets_the_owned_fn` fails on `origin/master` (467c5ee) on a GCC 13.3 host, with or without the elaborator change of [[elab-dependent-record-match-field-swap]] (checked by running the test with master's `crates/elab/src`).

The panic is the negative control's assertion at `crates/cli/tests/native_lift_obj.rs:439` (`!said.contains("the claim is false at")`). For the buggy `c_max` (`Cmov(BE, Rax, Rsi)`):

- the whole-claim `c_max_meets_spec … { by bv_decide() }` now ends with `the tactic made more than 10000 requests without finishing`, rather than the `the tactic failed` the test expects first;
- the at-arguments claim's refusal says `bv_decide: the claim is false at b = 9223372036854775808, a = 0` (then `counterexample: a = 1, b = 0` from small-value evaluation), which the test asserts it must not.

So either bv_decide's search or its refusal wording changed under the test. The rest of the suite (4340 tests) passed on the same run.

## Done when
The test passes on a GCC 13 host again: either bv_decide refuses the buggy claim within its request budget with the wording the test reads, or the test's assertions are updated to the new (intended) wording.
