---
title: A type declaration nothing uses is not checked
status: open
labels: [frontend,elaboration,diagnostics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A type declaration that nothing in its own module uses is not checked, so
a module can pass `heather check` with a type no one can use:

```
// m1.hthr
inductive A { A_X(f: Foo) }        // m1.hthr: ok
record R { g: Foo }                // ok as well

// m2.hthr
import m1;
fn g(a: A) → A { a }
// m2.hthr:2:11: error[resolve/unbound]: unknown type `Foo`
```

A `fn` with the same unknown type in its signature is refused at once
(`unknown type `Foo``, at the name). A use in the same module reports the
field, at the field. A use in another module reports `Foo` at a position
in the importing file, where there is no `Foo`. A use as a value
(`def T: Type = A;`) says only "`A` cannot be used here".

Met in the x86-64 model ([[rattle-x86-model-adoption]]). The third batch's
`syntax/simd.hthr` printed Lean's `Empty` as a bare `False` without
importing `logic`, where `False` is Bool's constructor
([[branch-equations-silent-without-logic]]), in 15 constructors' fields
(`VecForm<False>`, `Packed<False>`). The module checked, was
reviewed and was committed, and the next batch's `syntax/instr` failed
with "`Instr` cannot be used here", which took a bisection over the SIMD
constructors to trace back. The importer now imports `logic` for it.

## Acceptance

- `m1.hthr` above is refused, at `Foo`, by `heather check m1.hthr`.
- So is an unused `record`, a parameterized `inductive`
  (`inductive A(T: Type) { A_X(f: Foo) }`) and a field naming a
  constructor in type position (`f: False` without `logic`).
- A use from another module, if the declaration still reaches one (a
  stale image), names the declaring module's file and position.
