---
title: Clippy's four warnings keep GitHub's check of master red
status: open
labels: [k1,tooling,testing]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`.github/workflows/web.yml` runs clippy of the newest stable Rust with `-D warnings`. Since 4f9448cf4
(2026-12-23 20:47 UTC) every push to `master` fails there. Rust 1.100 names four places, seen at 5c5c183a8:

| Where | What it says | Since |
| --- | --- | --- |
| `crates/syntax-v2/src/parser.rs:2410` | `ok_or_else` with a value that costs nothing: `ok_or(Error { … })` | eb0ba13dc |
| `crates/k1-omega/src/solver.rs:55` | `(left.next(), right.next());` builds a pair for nothing: `left.next(); right.next();` | 4544549b2 |
| `crates/elab-v2-arena/src/tactics/step.rs:470` | `unwrap` on `forward` after `is_some`: `if let Some(…)` | 10dbee6cb |
| `crates/elab-v2-arena/src/surface.rs:677` | A function with 8 parameters, one more than clippy likes | 0ee512c8e, and a parameter added later |

The changes for the first two are tried: clippy accepts them. The first two crates come before the third, so
GitHub's log shows only those.

To see what GitHub sees:

```bash
rustup toolchain install 1.100.0 --profile minimal --component clippy
CARGO_TARGET_DIR=target/clippy cargo +1.100.0 clippy --keep-going --workspace --exclude heather-core-kernel --no-deps --all-targets -- -D warnings
```

Until December 24 this also hid the tests, which came after clippy. They run first now.

## Done when

GitHub's run of a commit on `master` is green.

## Log

- 2026-12-24: At 98e997a14 there were eleven places: object files and the notation had added seven. All are repaired on
  `claude/scripts`, and clippy of Rust 1.100 accepts everything with `-D warnings`. Clippy 1.97, which the cloud
  containers have, names nine of the eleven, so they would have been seen here. But nothing outside GitHub runs
  clippy: `scripts/test` doesn't. Close this when GitHub's run of the merged commit is green.
