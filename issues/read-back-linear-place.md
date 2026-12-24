---
title: "`Native::place_of_item` reads back about `Linear`, where it was about `BitVec(64)`"
status: open
labels: [printing,tests]
area: diagnostics
created: 2026-12-24
updated: 2026-12-24
---

`native_reads_back` in `crates/k1-modules/tests/read_back.rs` fails since the merges of 2026-12-24 on `claude/next`, also at `03619d23d` without any other branch:

```
native::machine::copy_right::Native::place_of_item reads back as `Linear` instead of `BitVec(64)`
    printed: native::machine::copy_right::Native::place_of_item(x: Linear, n: Nat): x + BitVec::ofNat(1 * n) == x + BitVec::ofNat(n)
```

`Linear` is a name for `BitVec(64)`, so both say the same thing. In the source the equation is about `BitVec(64)`. As printed, the first operand decides, and that one is a `Linear`.

Either the statement in `lib/native/machine/copy_right.hthr` says `Linear`, or the printer writes the type where the first operand has another name for it.

## Done when

`scripts/test -p heather-k1-modules --test read_back native_reads_back` passes.
