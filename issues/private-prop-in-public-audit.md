---
title: Scope audit expects a public theorem to expose a private proposition
status: open
labels: [tests,elaboration,regression]
area: language
created: 2026-12-29
updated: 2026-12-29
---

On clean master `4fba1abcadc1e057b18f0a6b6f69c85965563b97`, run

```sh
scripts/test --isolate heather-elab-v2-arena audit_wave1 prop_inductive_and_prop_struct_scope_controls
```

The positive controls at `crates/elab-v2-arena/tests/audit_wave1.rs:299–300` mention `HiddenProp` and `HiddenSorted` in public theorem signatures. Both types are private. The elaborator rejects `t_priv_ind` with “public declaration exposes private type”. The test stops before reaching the remaining controls.

## Done when

The positive cases exercise inference from private propositions within their scope, the test still rejects inference for unmarked types, and the expected privacy of public interfaces has a separate check.
