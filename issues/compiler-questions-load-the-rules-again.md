---
title: Each question to the compiler gives the optimizer's rules to the kernel again
status: open
labels: [native,performance,modules]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather run main::sum 10,20,12` took 1.8 seconds at 7dd20fbec, and takes about 6 now. Loading on demand didn't change it (1.9 seconds before and after e9b9789f5). The merge with the proved optimizer did: 2.8 seconds at
86f8561e0, 6.1 at 22b0ec098, its merge. Four cores, everything in the cache.

One cause is the optimizer's rules. Each question to the compiler is a small module that imports it (`Client::elaborate` in `crates/k1-modules/src/lazy.rs`), and a run asks five times and opens one more. Each time all imports that it needs
are given to the kernel again. For the first question these are 5,741, and that takes 0.41 of its 0.57 seconds. 38 of them take 0.30: the `rules` of each `rule theorem` in `lib/native/optimize/standard.hthr`.

| | milliseconds |
| --- | --- |
| `Standard::div_power::rules` | 24 |
| `Standard::mul_power::rules` | 18 |
| `Standard::rem_power::rules` | 17 |
| `Standard::add_zero::rules` | 4 |
| any other import | at most 4 |

They were checked when `standard` was, and `add_checked` in the kernel goes through them once more. They are definitions with their proof inside.

**What would help**

1. The proof in `rules` as a theorem of its own. A theorem's body isn't loaded, so the definition would be small. This saves about 1.8 seconds of a run, and as much of each `heather build`.
2. A question that starts from what the one before it had loaded. A copy of a module takes 10 to 20 milliseconds, and loading takes 500.

The rest is what [[proof-loads-what-it-mentions]] describes: before the first question, 1.4 seconds go to opening 758 modules.

**Done when** `heather run` takes less than 2 seconds again.
