---
title: Master red 2026-12-07 (native_lift_obj)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-07
updated: 2026-12-07
---

Nightly sentinel at `0de481013d61` (merge of #957).

`== suite: 4341 passed, 1 failed, 3 ignored ==` in 1408 s (fresh box, exact images).

Failing target: `crates/cli/tests/native_lift_obj.rs`
(`lift_obj_mode1_meets_the_owned_fn`, `native_lift_obj.rs:439`, 40.5 s).

From `target/sentinel/suite.log` (`[done 302/315] ... FAIL (exit=101, 1 failed)`),
after unrelated lint warnings (bitvec.hthr:2718, x86_64.hthr:710, 1656–1662, …):

```
error: `by bv_decide(…)`: the tactic made more than 10000 requests without finishing
error: unbound name `c_max_meets_spec`
```

Bisect: none. Report: "The last green run (c20d70183960) is not an ancestor of
this commit; no bisect." Relocation audit from c20d70183960: "a library check
failed" (`target/sentinel/relocation-audit/check.log` was not present afterwards).

One failing target, so it looks like a single cause; the logs do not say which
change introduced it.
