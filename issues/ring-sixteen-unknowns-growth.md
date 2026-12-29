---
title: Small kernel cost of ring with sixteen unknowns exceeds the baseline
status: open
area: tactics
labels: [tests,proofs,performance,regression]
created: 2026-12-29
updated: 2026-12-29
---

On clean master `4fba1abcadc1e057b18f0a6b6f69c85965563b97`, run

```sh
scripts/test --isolate heather-k1-corpus growth growth
```

At `crates/k1-corpus/tests/growth.rs:104`, the `ring, many unknowns, 16` case uses 657,988 steps in the small kernel. The recorded value is 530,250, a rise of about 24%. The existing case tracks [[ring-certificate-kernel-cost]].

## Done when

Locate the extra work, account for the change and get the growth test passing with the case still measuring all sixteen unknowns.
