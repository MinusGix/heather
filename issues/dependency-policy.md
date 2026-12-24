---
title: Which outside code Heather may use
status: open
labels: [meta, kernel, tooling]
area: infrastructure
created: 2026-07-24
updated: 2026-12-24
milestone: [none]
---

Who trusts a proof trusts the kernel, and with it each library that the kernel uses. Everything else may use
outside code when it helps.

Today, from `Cargo.lock`: the workspace has one outside dependency, `cc`, with what it needs. It is used while building
`crates/sat`, to compile the C++ solver in `vendor/cadical`. The kernels `crates/k1`, `crates/k1-arena` and `crates/core-kernel`
have none, and `unsafe` is forbidden in the whole workspace except in `crates/sat`, which calls the solver. The solver
isn't trusted: the kernel checks its refutations.

## Rules

- **Kernels: none.** An exception needs the exact version pinned, its whole code read, a written reason why it doesn't
  touch a rule of the logic, and no dependencies of its own. One such exception was made in the old kernel (`typed-arena`).
- **Above the kernels: allowed**, at the edge, so that a library user of the elaborator doesn't get it too.
  Example: a crate for terminal colours may be used by `crates/k1-cli` but not by `crates/elab-v2-arena`.
- **Not wanted, with reasons that still hold:** parser libraries (`chumsky`, `winnow`, `nom`: messages and recovery are the
  work, and they'd get worse), `proptest` and `quickcheck` (making well-typed terms is our own logic, and printing large failing
  terms has filled the memory), `thiserror` (saves little).
- `salsa` or a similar framework: decided against on 2026-09-04.

## To do

- [ ] Write these rules in `docs/trust-base.md` or `docs/agent-policy.md` and close this issue. Neither says it today.
- [ ] A test that `Cargo.lock` has no outside crate under the kernels.
- [ ] `heather` can't be built without a C++ compiler, because of the solver. Say whether that is fine, now that
  [[no-c-in-the-build]] removes C from what Heather compiles. A build without the solver would only lose the
  tactics that call it, and the page in the browser needs one ([[wasm-build]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/dependency-policy.md`.
