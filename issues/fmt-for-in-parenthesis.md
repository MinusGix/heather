---
title: fmt drops the space between `in` and a parenthesis
status: closed
labels: [formatter]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-25
---

`heather fmt` makes `for i in(32: u64) {` out of

```heather
for i in (32: u64) { … }
```

It seems to take `in` for a function that is called. Two programs in [bench](../bench/README.md) have such loops (`matmul` and `sha256_block`), with the space put back by hand.

**Done when** `fmt --check` accepts these two files.

## Where it stood

Mended in the next layout (`Rules::mends` in `crates/syntax-v2/src/next.rs`), with a test. It is closed when `heather fmt` follows that ([[formatter-keeps-line-breaks]]).

## Log

- 2026-12-25: Closed. `heather fmt` follows [the layout](../docs/library/layout-design.md) now (`crates/syntax-v2/src/next.rs`), with a test for this.
