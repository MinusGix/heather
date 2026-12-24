---
title: Connect the Lean consistency proof with what the kernel checks
status: open
labels: [kernel,soundness]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`K1.Model.consistent` in [`lean/k1`](../lean/k1/README.md) covers data types now, but it is a
theorem about rules written down in Lean. The premises of `SigValid` are close to what `crates/k1` checks,
and nothing proves that they are the same.

In the order that I'd do them:

1. The kernel checks a declaration once, with level parameters. The theorem asks for the typing at
   each instance in use. `HasType.substLevel` says that typing survives putting in levels. It
   needs `LevelSubst` for the signatures that `SigValid` builds, and the bound on `Sort`.
2. While the kernel checks a later constructor, earlier ones are already in its environment. The theorem
   only has the families there. This needs a lemma that a constant which isn't mentioned can go.
3. `CheckSound` has a checker in Lean for the core rules. With data types, perhaps 1,000 more lines, it could check
   the library itself.

What the theorem leaves out on purpose is in
[the plan](../docs/kernel/k1-metatheory.md#what-this-theorem-doesnt-say).
