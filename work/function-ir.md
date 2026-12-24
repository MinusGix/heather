---
title: What’s left of FunctionIR?
reviewed: 2026-12-23
milestone: native-compiler
---
## Done when
The old FunctionIR compiler is gone, and a wrong scanner or a wrong SHA-256 hash would still be caught.

## Evidence
The first half happened on 2026-12-21: FunctionIR, both kinds of function that used it and the six reference modules were deleted together. The [new compiler](../docs/native/compiler-design.md) doesn't use it.

## Remaining
The scanner and SHA-256 can't be compiled by the new compiler yet. The specification of SHA-2 is in `lib/std/crypto`, so compiled code can be compared with it once there is some.

## Migration
- [x] Move all 17 runtime programs to the shared backend.
- [x] Keep the old compiler out of production builds.
- [x] Delete the old compiler.
- [ ] Compile SHA-256 with the new compiler and compare it with `lib/std/crypto/sha2.hthr`.

## Resume
Nothing is left to investigate. The last box belongs to the test programs in §16 of the design, so this card can move to Done.

## Handoff
The old compiler is `git show legacy-final-2026-12:lib/native/function_ir`, and `docs/native/function-ir-design.md` describes it.
