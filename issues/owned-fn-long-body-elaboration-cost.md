---
title: owned fn: elaboration grows superlinearly in a loop body's statements (12 writes exhaust 8 GiB)
status: open
labels: [ownership,performance]
area: heather-in-heather
created: 2026-12-03
updated: 2026-12-03
---

Elaborating an `owned fn` whose loop body is a run of independent
read-modify-writes grows much faster than the body: for

```
owned fn wide(w: &mut List<u64>, n: u64) {
    for i in 0..n {
        w[0] := w.nth(0).unwrap_or(0) + i;
        w[1] := w.nth(1).unwrap_or(0) + i;
        …   // m such statements
    }
}
```

the declaration's kernel steps (`heather check --timings`, the `owned fn`'s
own item) measured, with `m` statements: 2 → about 1.0M, 4 → about 1.0M,
6 → about 3.1M, 8 → about 11M, 12 → the 8 GiB rail (`memory allocation
failed`) before `compile-owned` is reached. No `let` is shared here (unlike
[[owned-reflector-let-sharing]]); each statement reads the list the
previous one wrote, so the list's value term may be what grows (each
`w.nth(j)` spells the list after every earlier write).

Found while stress-testing staged `compile-owned` certificates
([[compile-owned-certificate-fuel]]): the certificate side now states a
long routine a part at a time, so the program sizes it can certify are
bounded by what an `owned fn` can elaborate, i.e. by this. SHA-256's
`schedule` (one step per pass) elaborates; four steps per pass do not.

Wanted: the generated checks (`::checked`, `::placed`) and the reflected
program linear in the body, or a measured explanation of where the growth
is and a workaround in `docs/proof-patterns.md`.
