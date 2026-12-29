---
title: K1 rejects the loop before the native reader can diagnose the repeated change
status: open
labels: [k1,native,reader,diagnostics,regression]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

Reproduced on a clean checkout of master `4fba1abcadc1e057b18f0a6b6f69c85965563b97` with

```sh
scripts/test --isolate heather-k1-cli native_read a_block_is_used_up_by_a_change
```

The third case in `BLOCKS` in `crates/k1-cli/tests/native_read.rs` copies `s` into `t` in every round, changes its first word and reads it back.

```heather
let mut t := s;
t[0] := i;
sum := sum + t.get(0, Slots::written_set(s, 0, i, by omega));
```

The test expects a message at `t.get` explaining why each round would change a block from outside the loop. Instead the first error in `f0_2.hthr` is “K1 rejected declaration” at 7:38 and the reader skips `f::native` since it uses `f`. See [[check-loses-the-place-of-a-refusal-by-read]] for another case involving the location of a refusal.

## Done when

The definition of `f` checks, the reader points at the use of the changed block and the isolated test passes.
