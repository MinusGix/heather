---
title: The native compiler rejects kruskal_lists before the comparison with C
status: open
labels: [tests,ownership,native,regression]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

Reproduced on clean master `4fba1abcadc1e057b18f0a6b6f69c85965563b97` with

```sh
scripts/test --isolate heather-k1-cli race programs_in_bench_give_the_answers_of_c
```

At `crates/k1-cli/tests/race.rs:8` the runner reports that `kruskal` compiled in the previous run. Now the diagnostic points at `exports = ["kruskal::kruskal_lists"]`. It says the program needs the old contents of a changed buffer or passes two buffers which may alias to a function that changes one. The test never reaches the comparison of answers for this program.

See [[spanning-forest-as-machine-code]] for the algorithm and [[owned-packed-records-followups]] for ownership of data in buffers.

## Done when

The native compiler accepts the benchmark with its ownership checks in place and the test compares its output to C successfully.
