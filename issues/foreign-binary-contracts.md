---
title: Prove things about functions that a C compiler made
status: open
labels: [native, x86, linking, analysis, lost-in-cutover]
area: heather-in-heather
created: 2026-11-11
updated: 2026-12-31
milestone: [hih-foreign-code]
---

Someone has a function that a C compiler made and wants to know something about it for sure: that it
returns the right answer, or only that it doesn't write outside the memory it was given.

The previous toolchain could do this for small functions. `heather lift-obj file.o name` read the
bytes, wrote them as a Heather module and proved that they are that program. With it, GCC's `max`,
its loop in `sum_bytes` and its `memchr` were proved to return the answer of a Heather function,
without axioms. `heather audit-obj` made a list for a whole file: proved, only read, or refused, and
why. Neither command exists today.

## Where to start today

`lib/x86` is a much better base: it decodes every instruction and has their effects. The old model
refused 21 of a sample of 39 small routines in the style of Linux and zlib, mostly because it lacked
the instructions. What is needed:

1. A command that takes a function's bytes out of an object file and writes them as a Heather module,
   together with their hash. Relocations are refused at first.
2. Decoding in the kernel, with `lib/x86`'s own decoder.
3. Proofs over a view of one thread (`lib/x86/Thread`). It has no rules yet for vectors and some
   other instructions ([[x86-view-more-instructions]]).
4. `bv_decide` for code without loops, and one invariant for each loop.

A small proof should be short enough to read. The first one wasn't.

## What Minus decided (2026-11-11)

- Wanted, but not essential and not soon. Calling outside functions, and being called by them, will
  be needed.
- Two ways to have a contract: assume it as an axiom, or prove it from the bytes when linking. A
  proof goes as far as the caller needs: a sort returns something sorted, not "is quicksort".
- A foreign library is a namespace with a model of its state and many theorems over it (think of
  SDL2 or OpenSSL). An `ensures` line on each declaration was rejected.

## Read first

`docs/surveys/foreign-binaries-survey.md` and
`docs/native/verified-drop-in-equivalence-design.md` (§6.1 has the results). The code is in
`git show legacy-final-2026-12:crates/cli/src/lift_obj.rs` and `audit_obj.rs` beside it, the proofs
in `legacy-final-2026-12:crates/cli/tests/fixtures/lift_obj/`.

The text before the move to K1: `git show legacy-final-2026-12:issues/foreign-binary-contracts.md`.

## From merged issues

- [[lift-obj-generated-decoder]]: Unmeasured: what decoding a whole function with the full decoder costs in the kernel. A report should tell apart instructions that aren't x86, those without a rule in the view yet, and code that nobody has proved.

## Log

- 2026-12-31: [Decode a symbol or inventory the file](../examples/c/README.md#decode-an-existing-function)
  uses the K1 decoder on ELF and COFF. The `Program` proof is available
  to a caller, with explicit CPU features. A scan of `timer.c.obj` from
  the Windows Clang build checked six of ten names, including 268
  instructions in the interval for `uv_timer_stop`. All 57 direct
  relative targets there land on instructions. Four other functions
  need relocations. [The IPv6 proof](../docs/surveys/c-libuv-shift.md)
  uses an interval in a local symbol and goes through execution on
  both ABIs. See [[x86-closed-decoder-consumer]] for the cost of using
  the decoder term in a path proof.
- 2026-12-30: [Automatic frame checks](../docs/surveys/c-frames.md) now cover 182 of
  2,120 global text definitions in six CMake builds, including 20 stores.
  [The byte search](../examples/c/README.md#check-an-object-you-already-have)
  also checks a source property, loop invariant and result against an
  existing object. Linking this evidence to the import obligations of
  arbitrary clients is still open.
