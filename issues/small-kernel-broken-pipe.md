---
title: The small kernel does not finish Error::says_broken_pipe in the library test
status: closed
labels: [kernel,tests,performance]
area: kernel
created: 2026-12-29
updated: 2026-12-29
---

On unmodified master `318cda327d7ef09b6e28eb423b968cdfd4d9985e` the following test reports a single new unfinished declaration.

```sh
scripts/test --isolate heather-k1-cli library the_rest_of_std_in_the_small_kernel
```

The reference kernel does not finish `std::world::error::Error::says_broken_pipe` in the 5,000,000 steps that this test gives each declaration. The result is the same in the full run and in isolation. The test reports 16,472 declarations, 1,050 unfinished, 1,081 names on the list, one new name and no missing names.

Commit `e57bca79d` added the case for error number 32 and its `Refl()` proof in `lib/std/world/error.hthr`. The neighboring proofs `says_another` and `says_missing` are already on the list for `std::world`. See [[small-kernel-repeats-shared-terms]] and [[small-kernel-names-what-it-skips]].

## Done when

The test passes at the same limit. Prefer making the proof finish. If it has to rely on the fast kernel, explain the cost when updating the list as described in [the replay guide](../crates/k1-cli/tests/unfinished/README.md).

## Log

- 2026-12-29: On clean master `48f9dc492bef7ac1e45c6b8c46fb15901ebe7222` the same isolated test found `Error::says_broken_pipe` as the only new name among 1,048 unfinished declarations out of 16,467.
- 2026-12-29: Closed after merging master `4fba1abcadc1e057b18f0a6b6f69c85965563b97`. The library tests passed at the original limit. The proof is now among those listed in `crates/k1-cli/tests/unfinished/std.txt`, so it still relies on the fast kernel in this test.
