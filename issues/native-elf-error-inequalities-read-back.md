---
title: Two ELF error inequalities read back as u64
status: open
labels: [tests,elaboration,regression]
area: language
created: 2026-12-29
updated: 2026-12-29
---

On an unmodified checkout of `318cda327d7ef09b6e28eb423b968cdfd4d9985e` this test reports two mismatches in 8,745 statements, both in isolation and in the workspace suite.

```sh
scripts/test --isolate heather-k1-modules read_back native_reads_back
```

`Elf::Raw::err8_ne_ok` and `Elf::Raw::err10_ne_ok` in `lib/native/elf/sound.hthr` use `BitVec::of_nat(8, n := 64)` and `BitVec::of_nat(10, n := 64)` in their premises. Printing the first theorem gives `8 != Elf::Raw::ERR_OK`. When reading that text again the number takes its type from `ERR_OK`. Both statements read back as `u64` where the source gives `BitVec(64)`.

See also [[three-native-statements-read-back-as-bits]]. This test concerns how the statements are printed and elaborated again.

## Done when

Both statements round-trip and the test accepts the native library without expanding its exception list.

## Log

- 2026-12-29: The same two statements failed on clean master `48f9dc492bef7ac1e45c6b8c46fb15901ebe7222` after the changes to bit vectors. The first isolated run stopped with SIGKILL before reporting a result. Repeating the command with the populated cache and the same limits gave 8,743 of 8,745.
- 2026-12-29: On clean master `4fba1abcadc1e057b18f0a6b6f69c85965563b97` the same two statements failed out of 8,743. After the cold run was killed, repeating the isolated test with the same limits and a populated cache reproduced the suite result.
