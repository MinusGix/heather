---
title: "`scripts/fmt` rebuilds `heather-cli` on every call"
status: open
labels: [infrastructure,tooling,ergonomics]
area: infrastructure
created: 2026-12-01
updated: 2026-12-01
---

`scripts/fmt` unconditionally invokes `cargo build --quiet --release -p heather-cli`
before running `target/release/heather fmt` (`scripts/fmt:30`), which pays a
Cargo build/fingerprint pass (and relinks when build flags differ) on every
formatting call even when `target/release/heather` is already up to date and
only `.hthr` files changed.

Found while formatting ownership proof modules (`lib/lang/ownership/`).

## Wanted

Avoid unnecessary rebuilds in `scripts/fmt`—either add a `--no-build` flag /
env opt-out, or skip `cargo build` when `target/release/heather` exists and is
newer than `crates/` + `Cargo.toml` / `Cargo.lock` (while keeping the full
build path for CI / `--check` when stale or missing).

Related: [[heather-formatter]].
