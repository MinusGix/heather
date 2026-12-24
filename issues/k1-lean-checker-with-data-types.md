---
title: Connect the Lean consistency proof with what the kernel checks
status: open
labels: [kernel,soundness]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The consistency proof in [`lean/k1`](../lean/k1/README.md) covers data types, but it is a
theorem about rules written down in Lean. Nothing proves that `crates/k1` follows them.

1. **Done.** The kernel checks a declaration once, with level parameters. The theorem asked for the typing at
   each instance in use.
2. **Done, in the kernels.** While they checked a constructor, earlier ones and η of a structure were already in the environment. The
   theorem only has the families there.
3. **Open.** `CheckSound` has a checker in Lean for the core rules. With data types, perhaps 1,000 more lines, it could check
   the library itself.

[What still separates the theorem from the Rust code](../docs/trust-base.md#1-the-rules) is one short list. What
the theorem leaves out on purpose is in [the plan](../docs/kernel/k1-metatheory.md#what-this-theorem-doesnt-say).

## Log

- 2026-12-24: Step 1. `Checked` in `Finite.lean` states what the kernel accepts, in its own rules and with one check per
  declaration. `Checked.empty_needs`: a proof of `Empty` in it needs `Sort 3` or higher.
- 2026-12-24: Step 2. I had planned a lemma that a constant which isn't mentioned can go. For constructors a model
  could give it. For records I found no way, because an earlier field can have an empty type while the first
  model has something in the record. So the kernels changed instead: both add constructors and projections after
  all of them are checked, and turn η on after that. `raw` already refused a block where one mentions another, so they accept the same blocks as before.
