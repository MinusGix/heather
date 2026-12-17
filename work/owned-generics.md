---
title: Call polymorphic owned functions from Rust
reviewed: 2026-12-16
milestone: nh-ownership
---
## Done when
The same generic ring operation runs through typed Rust bindings with signed and unsigned elements.

## Evidence
`lib/native/data/poly_containers_native.hthr` defines the generic operation. `crates/linked/tests/poly_linkage.rs` exercises the compiled exports. See [[owned-poly-records-and-containers]] and [[owned-poly-template-checking]].

## Remaining
This establishes the linked examples. A fresh export still needs evidence connecting its arguments and writes to the source call. See [[owned-fn-source-pin]].
