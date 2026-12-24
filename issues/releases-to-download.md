---
title: Releases that can be downloaded
status: open
labels: [lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

To try Heather today you need Rust, GCC, the `mold` linker and a build from the source. The version is `0.0.1` in
every build, and nothing compares a program with the library beside it. The old toolchain had a script
that staged a bundle which could be moved anywhere: the program, the library and a filled cache.
`scripts/package-release` and `scripts/warm-release-cache` still build the removed crate `heather-cli`.

What someone should be able to do:

```sh
tar xf heather-0.1.0-x86_64-linux.tar.gz
heather-0.1.0/bin/heather new hello && cd hello && ../heather-0.1.0/bin/heather check
```

- `heather` already finds a library beside it ([projects](../docs/infrastructure/projects-and-packaging-design.md), §2 and §4),
  so a bundle is two copies, without a cache: the standard library checks in seconds.
- A version that means something, and a message when program and library don't fit.
- A small test that unpacks the bundle in an empty directory and runs the lines above.
- Whether and where to publish is Minus's decision.

Reusable: `git show legacy-final-2026-12:scripts/package-release`.
