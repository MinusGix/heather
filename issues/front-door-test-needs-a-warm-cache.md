---
title: documented_commands_work fails the first time in a new checkout
status: open
labels: [tests]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

`scripts/test -p heather-k1-cli --test front_door` in a checkout whose `target/k1-cache` has no compiler yet:

> assertion `left == right` failed: book/src/getting-started.md: target/release/heather run examples/first-steps/hello.hthr  
> left: "Hello!\nChecking the compiler, which is a part of the library, before its first use. This takes a minute or more, once.\n"

`documented_commands_work` compares what the command prints with the page, and the line about the compiler is only there the first time. The second run passes. A full `scripts/test` doesn't show it, since something before it has checked the compiler by then.

**Done when** the test passes with an empty cache too. For example, `stable` in `crates/k1-cli/tests/front_door.rs` leaves out that line, or the test runs `heather run` once before it compares.
