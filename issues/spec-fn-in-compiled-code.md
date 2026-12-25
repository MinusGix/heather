---
title: Refuse to compile a function that calls a spec fn
status: closed
labels: [k1,native,language]
area: language
created: 2026-12-24
updated: 2026-12-24
---

K1 parses `spec fn` and then forgets the word: the syntax tree has it (`Surface::Modifier` in
`crates/syntax-v2`), and no compiled module does. So `heather build` refuses a `spec fn` that is exported
itself, which it sees in the source, but not one that an exported function calls:

```heather
spec fn slow_sum(xs: List<u8>) → u8 { … }
fn total(xs: List<u8>) → u8 { slow_sum(xs) }    // heather build --export total compiles both
```

The reader opens `slow_sum` like any other function, and nothing says that code meant for proofs was compiled.

**What is needed:** the module's segment records which declarations are `spec`, and the reader (`by read`, in
`crates/elab-v2-arena/src/tactics/read`) refuses to open one in a place that computes, and names it. Types and
proof arguments may mention one, as the [design](../docs/language/spec-functions-design.md) says. That design was built for the toolchain before K1.

**Done when** `heather build --export total` above is refused, and names `slow_sum`, while a function whose *precondition* uses
a `spec fn` still compiles.

2026-12-24: done. A `spec fn` gets a row in a table of its own, as `register native` does, so a module that imports it knows. The reader refuses to open one, and `by read` to
make code for one. The test is `wrong_requests_are_refused` in `crates/k1-cli/tests/executables.rs`.
