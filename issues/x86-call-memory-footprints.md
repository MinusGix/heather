---
title: Specify caller and callee memory footprints across calls
status: closed
labels: [compiler,x86,memory,proofs]
area: heather-in-heather
milestone: [hih-memory, nh-library]
created: 2026-09-07
updated: 2026-12-24
---

## Scope

Replace the first arithmetic leaf's whole-memory preservation requirement with
an explicit call memory contract. A callee may overwrite its own frame and leave
dead stack bytes changed after restoring RSP. Protect caller-owned live memory
and the return address while accounting for explicitly shared or writable data.
This issue owns the x86 call instance of frame reasoning, not a new general
separation logic or an allocator.

## Acceptance

- Describe caller-protected regions, callee frame bounds, return slots, and
  explicitly authorized shared-memory effects. State aliasing, disjointness,
  address-wrap, and access-policy premises.
- Separate restoring RSP from restoring memory contents. Permit callee-local
  bytes to remain changed while proving preservation outside authorized writes.
- Give composition rules for nested calls and frame allocation/release; a child
  must not acquire permission to overwrite a parent's live slot or return slot.
- Keep stack capacity, alignment, normal-return conditions, and byte access
  obligations explicit. No fault or termination guarantee follows from a frame
  predicate alone.
- Exercise neutral initial memory, a changed dead local, a live caller slot,
  authorized pointer effects, and overlapping regions. Reject a write to a
  protected live slot and corruption of a return address.
- Migrate the leaf memory contract without weakening the existing result,
  preserved-register, return-target, or fetched-execution claims.

## What it assumes from elsewhere

- [[state-location-and-frame-kit]] owns general locations and frame composition.
- [[byte-memory-access-model]] owns memory access and disjoint update laws.
- [[x86-calls-stack-frames]] supplies the existing near CALL/RET execution slice.
- [[named-abi-contracts]] owns naming and composing calling-convention policies;
  a convention alone does not determine a function's pointer effects.
- [[x86-caller-stack-locals]] supplies the first non-forwarding caller customer.

## Log

- 2026-09-07: Implemented WritesOnly over a generic observable read carrier, union composition, footprint inclusion, protected reads, and CallMemoryPolicy with disjoint private/shared writes. NativeIntegerCallContract now carries memory effects instead of whole-memory equality; the ELF instance preserves Option byte observations. Focused controls cover neutral memory, changed private bytes, combined shared effects, overlapping-policy rejection, protected live/return bytes, and missing RSP restoration. Generic frame allocation/release and extent/aliasing interfaces remain follow-up scope.
- 2026-09-07: Validated the migrated contract and live-local customer with the full fresh-native-cache suite: 2,490 passed, 0 failed, 5 ignored. [[x86-caller-stack-locals]] is complete; this issue retains generic frame allocation/release and extent/aliasing obligations.

- 2026-09-08: [[x86-reusable-callee-certificates]] adds a running two-call customer whose callee writes its own eight-byte frame and leaves the dead bytes changed. Generic frame allocation/release and extent/aliasing interfaces remain here.

- 2026-09-08: The private-frame customer required staged byte-address exclusions for eight-byte words. Investigate reusable region-disjointness and word-preservation interfaces so callers do not manually assemble byte-pair obligations. Include overlap, wraparound, and access-right premises; byte-level effects remain the checked foundation.
- 2026-10-28: Bookkeeping: WritesOnly, CallMemoryPolicy and NativeIntegerCallContract, which the 2026-09-07 entries record, are no longer in lib/ or crates/. They went with the per-function call path in the B1/B2 burns and survive only under probes/ and in older docs. The live successors are [[wp-proved-memory-contracts]] (footprints for Proved items) and [[native-procedure-contracts]] (compiled procedure contracts). Found while writing docs/surveys/wp-preserving-compilation-survey.md.
- 2026-11-09: 2026-11-09: footprints as interval sets are filed as [[address-interval-sets]].
- 2026-11-11: The call contract of the proved function compiler now states its stores: `Stack::Wrote(i, before, after)`, stores of words below the return address at offset `i` (docs/native/native-one-compiler-design.md §2.1, round U1). Callee-local bytes may stay changed; the caller's words and the return address follow (`wrote_unchanged`), nested calls compose by `wrote_deeper` and `wrote_trans`. Still here: authorized writes to shared memory (U4's lent spans written) and the controls for them.
- 2026-11-11: Authorized writes to shared memory are stated (U4 step 4a-1 of [[native-one-compiler]], `lib/std/arch/x86_64/x86_64_lending.hthr`): `Stack::WroteIn(i, spans, before, after)` is stores of the callee's own words below `i` or of one byte of a span it was lent to write, and `Loan` is what the caller owes for the spans (the aliasing, disjointness, canonical-address and writability premises, as laws at every memory). What a caller keeps follows: its words up to `top`, the code, a span nobody writes. The controls so far are abstract (`x86_64_lending_tests.hthr`: a store into a span lent to read is not such a store; no lending has a written span that starts where another does). The function compiler's contract uses them from step 4a-3; this issue closes when a compiled function that writes a span is held to them.
- 2026-12-24: Closed: done. Theorems say which memory code may read and write, and that the rest stays. lib/x86/Thread/Ranges.hthr (Range::Apart), lib/x86/Thread/Inside.hthr, lib/x86/Thread/Programs/Call.hthr; for compiled code the Home and Came structures in lib/native/machine/called.hthr and lib/native/machine/finished.hthr
