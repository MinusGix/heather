---
title: Automate the proof for calling an owned function from Rust
reviewed: 2026-12-17
milestone: nh-ownership
needs: [owned-generics, shared-lowering]
---
## Done when
You can export the ring buffer for another element type and Heather proves that Rust passes the right arguments, gets the right answer and sees the right changes to the buffer. You don’t have to write that proof again.

## Evidence
All 83 existing owned exports have proofs. One test shows why we need them. A function returns its first argument, so swapping the other two gives the right answer every time. Heather still catches the swap.

## Remaining
Each new export still needs its own proof. Heather should be able to work out how to pass the arguments from the function’s type. Proving that the algorithm itself is correct is a separate job.

## Resume
Start from a `poly_ring_push` binding and try a fresh instantiation, then a second signature. Separate the obligations determined by the signature from the algorithm laws. Document residual manual steps in `docs/native/owned-native-cli.md`.

## Handoff
See [[owned-fn-source-pin]], `scripts/owned-pin/README.md` and `crates/cli/tests/linked_exports.rs`. Require independent input and output encoder equalities and admission. Retain the ignored-argument counterexample and the `swapped_inputs` refusal in `lib/_tests/lang/ownership/owned_pin_boundary_tests.hthr`.
