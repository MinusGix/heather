---
title: Automate the proof for calling a Heather function from Rust
reviewed: 2026-12-23
milestone: nc-way-down
---
## Done when
You can export a ring buffer for another element type and Heather proves that Rust passes the right arguments, gets the right answer and sees the right changes to the buffer. You don’t have to write that proof again.

## Evidence
The 83 exports of the old compiler had such proofs, one written for each. One test showed why they're needed: a function returns its first argument, so swapping the other two gives the right answer every time, and Heather still caught the swap. The new compiler has one theorem for every routine it compiles, `finished`, so nothing is written per function. It says where C puts arguments and results. Rust wrappers don't exist yet.

## Remaining
Object files, and a wrapper for Rust whose types follow from the function's type. Records and generic functions at the boundary. Proving that the algorithm itself is correct is a separate job.

## Resume
Print the bytes and the theorem of one routine from `lib/native/examples/buffers.hthr`, and read what `lib/native/machine/finished.hthr` says about its arguments. Write down what a Rust wrapper has to promise for that theorem to apply. Do the same with two buffers.

## Handoff
See [native-way-down](native-way-down.md), [[native-library-exports-design]] and [[owned-fn-source-pin]], which lists what the old proofs checked. Keep the swapped-arguments example as a test: it is `swapped_inputs` in `lib/_tests/lang/ownership/owned_pin_boundary_tests.hthr` in the tag `legacy-final-2026-12`.
