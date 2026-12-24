---
title: A C function that Heather calls is an axiom
status: open
labels: [k1,native,language]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

Heather can't call a C function yet. When it can, the declaration has to say what the function does, and nothing proves that. Minus, 2026-12-24: "effectively any C function is an axiom that you get sanity from it and should be considered as such."

So this is an axiom, and is treated like one:

```heather
extern fn write(fd: u32, bytes: List<u8>) → Written    // how it is written isn't decided
```

- `heather check` lists it: `axioms: write`.
- `--deny-axioms` refuses it, and every proof that rests on it.
- `heather build` lists it for each exported function that calls it, in the output and in the header. Today it refuses any file with an axiom. That has to become: refuse axioms, except for these, which are named.
- Two different things are assumed: what the function returns, and that it keeps to the convention, returns, and changes only the memory that it was lent. The list should have both.

What can be tested when it returns should be, as with the preconditions of a function that C calls ([section 12 of the design](../docs/native/compiler-design.md#who-makes-sure-of-a-precondition)).
The meaning of such calls belongs to [programs and the outside world](../docs/language/outside-world-design.md). A proof about the C function's machine code would replace the axiom: [[foreign-code-checked-properties]].

**Done when** a Heather function calls one C function, `heather check` lists it as an axiom, and `--deny-axioms` refuses it by name.
