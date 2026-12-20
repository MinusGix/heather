# K1 full core

Base `2fe24d64e`. The project has a checked counterpart for **230/230 theorems** and **397/402 declarations**. The five missing definitions are solver metadata. All 38 instances are registered. The corpus uses no axioms, proof holes or deferred terms.

## Coverage

LOC counts physical lines including comments and blanks in the corresponding `.hthr` file. Each declaration count includes its theorems. Count one per top-level function, theorem (including evidence), record, inductive, class, instance or named `register def`. Exclude imports, exports, operator designations, registration directives without a definition, fields, constructors and generated globals. The K1 column includes helpers. Coverage uses only matched legacy declarations, so extra proofs cannot increase it.

| File | Legacy LOC | K1 LOC | Legacy decls/thms | K1 decls/thms | Matched | Coverage | Omissions and adaptations |
|---|---:|---:|---:|---:|---:|---:|---|
| bool | 863 | 466 | 145/108 | 149/110 | 145 | 100% | Four operator designations omitted. Explicit Boolean calls, branch eliminator and decision dictionaries. |
| clone | 150 | 63 | 19/5 | 23/6 | 19 | 100% | Explicit superclass projections and equality in place of inherited relation notation. Includes the list type used for structural cloning. |
| common | 27 | 7 | 0/0 | 0/0 | 0 | — | Import closure only. Selective exports and the external ordered-field closure are absent. |
| erased | 27 | 27 | 2/1 | 2/1 | 2 | 100% | Wrapper and eta law. No native erasure claim. |
| logic | 381 | 364 | 64/49 | 67/50 | 64 | 100% | Falsity uses `Void` backed by `Empty`. Adds squash uniqueness and the two carrier classes. |
| loop | 429 | 356 | 40/19 | 81/49 | 40 | 100% | Structural fuel recursion, explicit decrease proofs, shared induction lemmas and a local mutation result type. |
| option | 140 | 104 | 29/16 | 29/16 | 29 | 100% | Explicit matches, continuation arguments and decision bit. |
| option_result | 15 | 15 | 3/2 | 3/2 | 3 | 100% | Imports both carriers. |
| pair | 18 | 18 | 3/1 | 3/1 | 3 | 100% | Constructor match and equality transport for extensionality. |
| result | 35 | 31 | 10/2 | 10/2 | 10 | 100% | The carrier lambda fixes the error parameter instead of using `varies A`. |
| when | 264 | 145 | 39/22 | 34/22 | 34 | 87.18% | Five named rule definitions missing. Explicit squashed evidence. |
| world | 238 | 189 | 48/5 | 60/13 | 48 | 100% | Explicit order and evidence arguments. Local Nat decision and directed-order proofs. |
| **Total** | **2,587** | **1,785** | **402/230** | **461/272** | **397** | **98.76%** | **64 extra declarations including 42 helper theorems** |

The name audit in `tests/full_core.rs` checks 359 named declarations against the base sources, including every theorem, and counts instances per file. The cache harness checks the 38 instance registrations and the 11 grind entries. Excluding the five named solver definitions gives 397/397 ordinary declarations. This measures translated definitions and statements. It does not establish equivalence between two kernels or guarantee compatibility with legacy callers.

## What differs

- **Names and checking.** The module builder rejects namespace blocks as unsupported module items. `A::b` becomes `A_b`. The logical type `False` becomes `Void` to leave `False` available as a Boolean constructor. Records use `struct` and `Mk` constructors. Some parameters become explicit, change order or move into a dependent function result so case analysis specializes the hypotheses. Some type parameters are fixed to the small universe. Instance functions are registered, while most consumers take the dictionaries explicitly. The port builds on the checked wave 1 and 2 translations of the shared data and logic definitions.
- **Boolean notation.** The legacy designations for prefix `!`, `&&`, `||` and `<=` target standalone functions at a carrier. K1 linked designations require class projections and only accept a fixed operator set. Use `Bool_not`, `Bool_and`, `Bool_or` and `Bool_Le`. Composite decisions preserve the disjunction witnesses separately from their Boolean tests.
- **Prelude.** K1 uses transitive imports with a flat namespace. It cannot reproduce the eight selective export lists in `common`. Logic, Bool, Option, Pair and List are reachable. The external algebra, char, string and ordered_field modules are outside this core project. `when` consumes `common` and is the entry point. During development, importing `when` into the aggregate instead triggered an import-signature mismatch at `When_of_val`. The checked graph tests `when` as the final consumer, not as a dependency of a thirteenth module.
- **Proof search.** `when_val_rules`, `when_present_rules`, `when_option_rules` and `when_and_then_rules` are rewrite groups. `when_holds_rules` is a forward group. These five `register def` declarations depend on the legacy `solver_laws` values `GrindRule`, `grind_rule` and `name_of`. K1's registry accepts individual theorem paths. All eleven referenced lemmas are proved and registered, without the grouping, trigger or direction semantics. `Eventually_at_least_ev` is an ordinary checked theorem. The legacy `evidence` search and defaults such as `known` and `infer` are not reproduced.
- **Execution.** The port checks the carrier operations, with no claim about lowering binding statements, mutation, runtime erasure or native code. `Loop_passes` computes the 64-bit all-ones bound by recursion. The test never expands that entire Nat. `Loop_run_unfold` uses the definitionally equivalent `Solution` predicate. Separating the one-step equation and computing successor by cases keeps conversion of open loop terms within the module checker budget.

## Verification and release measurement

```sh
cargo test -p heather-k1-corpus --test full_core -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_core -- --nocapture --test-threads=4
```

Both test profiles run the cache and replay checks. The shell helper links the workspace release libraries with rustc because the corpus manifest has no direct modules dependency. The test elaborates the import graph with the arena, checks the reference declarations, rejects axioms before encoding and after replay, and writes a 403,084-byte wire stream (518 roots, 586 globals). The release helper builds an isolated copy three times. Each build is verified in K1 and the arena and its persisted registry is checked. Only the body of `logic.eq_rfl` changes in the copy. The proof hash must change and the interface must stay identical.

One release sample on Linux x86-64, Intel Xeon Platinum 8573C, rustc 1.100.1. A fresh module cache was used with prebuilt release libraries. The reported run followed the debug and release checks and ran separately. The measurements do not include Cargo compilation. Build times cover `build_file` only, excluding subsequent verification and registry checks. Replay time covers `k1::wire::replay` only in a new process, after reading the stream. Peak RSS is the process high-water mark from Linux `VmHWM` including input bytes.

| Phase | Wall ms | Rebuilt | .k1s bytes | .k1r bytes | Peak RSS KiB | Globals/s |
|---|---:|---:|---:|---:|---:|---:|
| Cold | 10857.237703 | 12 | 721,933 | 2,243 | — | 53.97 |
| Warm | 45.494859 | 0 | — | — | — | — |
| Opaque proof edit | 64.352001 | 1 | — | — | — | — |
| Independent replay | 8079.412458 | — | — | — | 7,184 | 72.53 |

The cold cache occupies **724,176 bytes** across both file types. Throughput counts all 586 kernel declarations including generated globals. Counting the 461 source declarations instead gives 42.46/s cold and 57.06/s on replay. Counting only the 397 matched declarations gives 36.57/s cold and 49.14/s on replay.
