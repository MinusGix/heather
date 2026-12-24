---
title: Say which rules of the C calling convention an exported function keeps
status: open
labels: [compiler,abi,semantics,proofs]
area: heather-in-heather
created: 2026-09-07
updated: 2026-12-24
milestone: [nc-way-down]
---

A compiled function and the C code that calls it must agree on more than where the arguments go. The
compiler's `Convention` (`lib/native/machine/routine.hthr`) names three things: the registers for
arguments, those for results, and those that keep their values. A theorem about an exported function
should also say which of the other System V rules C may rely on.

## What a convention has to say

For each item: the function keeps to it, the caller must provide it, or it isn't covered.

- the stack is aligned to 16 bytes at a call
- the 128 bytes below the stack pointer, which a leaf function may use
- the direction flag is clear
- the rounding mode and the masks of MXCSR and x87 are kept ([[x86-mxcsr-entry-assumption]])
- the upper bits of an argument narrower than 64 bits can be anything
- arguments beyond the sixth are on the stack, large results go to memory that the caller gives
- vector registers are not kept

## Rules

- A name for a convention is not evidence. A convention that covers only part of System V says so in
  its name.
- What a register holds after a call is "anything", not zero.
- A convention says nothing about what the function computes or which memory it changes. That is the
  function's own theorem.
- For a foreign function the convention is an assumption, and stays visible in every theorem that
  uses it.
- The rules for system calls are a different convention.
- The version of the ABI document is recorded (https://gitlab.com/x86-psABIs/x86-64-ABI).

## Done when

The convention for exported functions covers the list above, and a function that breaks one of the
rules is refused.

The text before the move to K1: `git show legacy-final-2026-12:issues/named-abi-contracts.md`.

## From merged issues

- [[open-component-refinement]]: To read before the design: CompCertO (Koenig and Shao, PLDI 2021, docs/papers/compcerto-koenig-shao-pldi2021.pdf). There a convention is a relation between the caller's state and the callee's, and two of them compose. Three questions: is our convention such a relation, can the steps of the compiler be composed in the same way, and is the boundary to Linux's system calls the same kind of thing?
