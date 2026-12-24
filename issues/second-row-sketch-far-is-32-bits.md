---
title: The sketch second_row.hthr doesn't check since an address has a constant of 32 bits
status: closed
labels: [bug, native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`scripts/test -p heather-k1-cli --test front_door` fails in `working_examples_check`, on `claude/next` eb47db323 without other changes:

```text
examples/compiler-sketch/second_row.hthr:131:94: error: type mismatch    expected: Bits(32), found: Bits(64)
examples/compiler-sketch/second_row.hthr:322:104: error: type mismatch
```

Since 5ff187c04 the constant of an address (`At.far`) is a `Bits(32)` that is read with its sign, and `at_address` adds `signed_far(r.far)`. The sketch still adds the constant itself, as 64 bits. The proof at line 322 needs that
`16 * q` with its sign is `16 * q`, which holds since it is small.

## Done when

`scripts/capped target/release/heather check --root lib --cache target/k1-cache examples/compiler-sketch/second_row.hthr` finds no error.

## Log

- 2026-12-24: The sketch is gone. What it had is in lib/native/machine/lanes since 640f3fb1b, for addresses with 32 bits, and checks there.
