---
title: Certificates that come with a binary and are cheap to check
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` has the kernel check its proof each time. `--proof sum.hthr` keeps it, and `heather check` proves it again, with the source and the library at hand. Someone who only gets `sum.o` has neither.

Minus, 2026-12-24, on whether the proof should always be written: "Doesn't have to be. It should always be correct/checked in whatever sense but not all cases need the proof." So it stays on request. This is for later: a certificate that travels with a binary and is
cheap to check.

**What makes it hard.** The proof rests on the compiler's own correctness, about 540 modules. Its last step has the kernel run the compiler, which takes 2 to 20 million steps for a small function. A certificate with all of that is much larger than the binary.

**Ideas, none tried**

- The proof as the kernel's own terms (`heather check --wire-out`), with the library's part named by its hash. Who has checked the library once needs only the last step.
- A checker that is itself compiled and proved, so that the last step runs as machine code.
- A section of the object file for it, which linkers leave out of a program.

**Done when** someone with a binary, its certificate and `heather` can check what the binary does without its source, faster than building it, and the documents say what they trust by doing so.
