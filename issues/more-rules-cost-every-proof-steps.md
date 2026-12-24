---
title: Each new rule of the optimizer costs all programs steps, and json_scan is over the limit now
status: open
labels: [native,optimizer,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

[json_scan](../bench/programs/json_scan/json_scan.hthr) compiled at fdc6c4a4b, and is refused at 54044eeb5:

> cannot compile json_scan: the kernel has to run the compiler for the proof, and this one takes more than the 100 million steps that one proof may take.

Its largest routine took 95 million steps, and takes 120 now. The other 36 programs of the race take more as well, also the 29 that run exactly as many instructions as before:

| Largest routine, millions of steps | fdc6c4a4b | 54044eeb5 | | Runs as many instructions |
| --- | --: | --: | --: | --- |
| `insertion_sort` | 9.0 | 12.6 | 1.40 times | yes |
| `automaton` | 6.7 | 9.3 | 1.39 | yes |
| `hash_probe` | 6.5 | 8.9 | 1.37 | yes |
| `json_scan` | 95.3 | 119.8 | 1.26 | refused |
| `utf8_valid` | 54.2 | 64.1 | 1.18 | yes |
| `lz4` | 50.1 | 54.4 | 1.09 | yes |
| `sha256_block` | 35.1 | 36.0 | 1.03 | yes |

In the middle of 37 programs it is 1.15 times. I didn't find out which of the rules it is, only that it's between these two commits.

**One routine more doesn't help.** With `string_end` as a routine too, the largest one still takes 105 million.

## What should happen

- **A rule costs nothing where it can't apply.** Rules about loops, for example, need only be tried in functions that have the loop they ask for.
- **The report says it.** `heather build --report --json` has `steps` for each function now, and `--report` names those above 75 million. A new rule can be judged by both: what it brings, and what it costs every proof.
- A higher limit is no quick way out. With `STEPS` in `crates/k1-cli/src/build/native.rs` at a billion, the compiler makes the 910 bytes, and then the proof about them is refused, since the elaborator has a limit of its own. It would also hide the trend.

## Done when

`json_scan` compiles in the race again, without more routines.
