---
title: Use a deterministic map for C import wrapper addresses
status: closed
labels: [native,k1]
area: heather-in-heather
milestone: [hih-foreign-code]
created: 2026-12-30
updated: 2026-12-31
---

## 🔴 ALSO FAILING ON MASTER

The corpus test `no_randomly_seeded_tables` fails on
`ed0f35c885552dd9f7a4975a6ac0986183bea81e`. In addition to the
two omega tables seen on `5fcd8dd7a60c21f2f86a976e6cc8071cbf961326`
it reports `wrap_start` at
[compile.rs](../crates/k1-cli/src/build/native/compile.rs).
The map locates guards on C returns. Omega uses the project
map since `994853506`. Use it for these addresses too.

**Done when** the corpus test passes and the C import link tests
still find their post-call guards.

On clean `99090f71e715fc7d8db78a3b6ccf29738470d160`,
`scripts/test -p heather-k1-corpus --test damage no_randomly_seeded_tables -- --exact`
gave **1 failed test, 0 passed**. Only the map at line 84 remained.

## Verification

At `3303b7c11` the wrapper table switched to the same deterministic
map used for other K1 addresses. With this change the focused corpus
check passed. All nine `extern_c` and three `multi_object` tests passed
on the integration with `99090f71e715fc7d8db78a3b6ccf29738470d160`.
These include typed C return checks, mixed imports, relocation counts
and a two-object proof.
