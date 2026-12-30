---
title: A C function that Heather calls is an axiom
status: open
labels: [k1,native,language]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-30
---

Heather can't call a C function yet. When it can, the declaration has to say what the function does, and nothing proves that. Minus, 2026-12-24: "effectively any C function is an axiom that you get sanity from it and should be considered as such."

So this is treated as an explicit external assumption:

```heather
extern fn write(fd: u32, bytes: List<u8>) → Written    // how it is written isn't decided
```

- `heather check` lists it: `axioms: write` (or distinguishes foreign `extern` assumptions from logical axioms; see below).
- `--deny-axioms` (now the default on `heather check` and `heather replay`) refuses it, and every proof that rests on it, unless explicitly allowed.
- `heather build` lists it for each exported function that calls it, in the output, in the header, and under `[presumed]` in `--contract` / `--note` (distinct from `[standard]` Linux/ELF/CPU assumptions). Today `heather build` refuses any file with an axiom; that becomes: refuse logical axioms, and allow named `extern fn` boundaries only when explicitly accepted and recorded in the contract.
- Two different things are assumed: what the function returns, and that it keeps to the convention, returns, and changes only the memory that it was lent. The list should have both.

### Boundary distinction & proposition rule (Minus, 2026-12-30)

See [trust-base.md §4](../docs/trust-base.md#4-axioms-and-external-boundaries) for the full four-tier taxonomy (logical `axiom`, `[standard]` platform/OS hypotheses, `[presumed]` foreign `extern fn`, and future external prover boundaries like `extern Lean`):

- **No arbitrary propositions from plain `extern fn`:** Foreign code declarations for C/Rust/C++/assembly must **not** be allowed to return arbitrary propositions (or assert arbitrary mathematical postconditions as global kernel `Decl::Axiom`s) without being explicitly treated as a full logical `axiom`. Plain `extern fn` operates on machine/data boundaries (and operational contract hypotheses, aligned with [`Elf::ExportedWithExterns`](../lib/native/object/compose.hthr)) so a wrong or buggy C spec can invalidate a binary's contract without proving `Empty` in pure mathematics.
- **Compositional discharge:** Multi-`.o` Heather-to-Heather `--extern` linking already proves `Elf::ExportedWithExterns` with zero kernel axioms and discharges callees via `Elf::compose_exported`. A proof about a foreign C object's machine code ([[foreign-code-checked-properties]]) should discharge a C `extern fn` in the same way, upgrading it from `[presumed]` to `[checked]`.

What can be tested when it returns should be, as with the preconditions of a function that C calls ([section 12 of the design](../docs/native/compiler-design.md#who-makes-sure-of-a-precondition)).
The meaning of such calls belongs to [programs and the outside world](../docs/language/outside-world-design.md).

**Done when** a Heather function calls one C function, `heather check` and `--contract` list its external boundary assumptions distinctly from `[standard]` Linux/ELF assumptions, arbitrary proposition returns are refused unless declared as a logical axiom, and default axiom checking refuses unapproved `extern fn` dependencies by name.
