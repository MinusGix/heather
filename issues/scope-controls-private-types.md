---
title: A scope test exposes two private types in public theorems
status: open
labels: [testing,modules]
area: language
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

At `8f47c229e31014e7cb79ef444e9b673fa21b0dc3`, a separate clean checkout gave
5 passed and 1 failed with `scripts/test -p heather-elab-v2-arena --test audit_wave1`.
The failure is `prop_inductive_and_prop_struct_scope_controls`.

The test wants a local proof filled from scope for a private proposition.
Its success block in [audit_wave1.rs](../crates/elab-v2-arena/tests/audit_wave1.rs)
declares both `t_priv_ind` and `t_priv_struct` publicly. Checking stops at
`public declaration t_priv_ind exposes private type HiddenProp`. The other
signature mentions the private `HiddenSorted` in the same way. See the
visibility checks in `23c7b20b5` and the tests in
[project.rs](../crates/k1-modules/tests/project.rs).

## Done when

The test again checks filling in both private propositions in a scope where
their signatures are allowed, for example by making both theorems private.
Keep an independent refusal for a public signature that exposes a private
type. Check both test targets.
