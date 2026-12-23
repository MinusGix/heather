---
title: Revise the book chapters for K1
status: open
labels: [k1,docs]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-23
---

Only `book/src/README.md` and `book/src/getting-started.md` describe the
current checker. A test runs their commands and code
(`crates/k1-cli/tests/front_door.rs`). The other eleven pages carry a banner
saying they describe the toolchain before the cutover.

- [ ] Rewrite each page against `crates/syntax-v2/README.md` and the tactics
  in `crates/elab-v2-arena/README.md`, then drop its banner.
- [ ] Add each revised page to `printed_code_is_checked_code`.
- [ ] Do the same for the legacy part of `docs/proof-guide.md`, or move it
  to `docs/archive/`.

## When

After the notation settles, which Minus decided on 2026-12-23. Numerals, powers,
named goals, division and method calls are changing now
([the plan](../docs/library/surface-plan.md)), and pages written before that
would have to be written twice.

Then write for someone who has never seen Heather: one small program or proof
that grows through a page, and the message you get when a step is wrong. Take
the examples from files that the test suite checks.
