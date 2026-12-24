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

**Where the time goes in a whole run**, measured by another session at 93dd6176b on a slower machine, everything in the cache:

| | seconds | of that, imports to the kernel |
| --- | --- | --- |
| open 755 modules | 1.04 | |
| 1. read the function | 1.07 | 0.66 |
| 2. ask for tables of constants | 0.96 | 0.65 |
| 3. compile the routine | 0.97 | 0.65 |
| 4. write the object file | 1.22 | 0.71 |
| 5. check the proof | 1.22 | 0.66 |
| start the program | 0.002 | |
| all | 6.9 | 3.3 |

The compiler itself is not slow: in question 3 the kernel runs it, with the optimizer, in 0.06 seconds (2.5 million steps). Checking the imported rules takes 55 million steps in the five questions together.
Only questions 3 and 5 say `by rules`. The others load the rules too. `Needs::of` in `lazy.rs` asks for the table `rule` as soon as a text says `by read`, but asking for it only with `rule` and `rules` changed
nothing: the rules are among what is wanted from the start by another way, which hasn't been found.

**What would help**

1. The proof in `rules` as a theorem of its own. A theorem's body isn't loaded, so the definition would be small. This saves about 1.8 seconds of a run, and as much of each `heather build`.
2. A question that starts from what the one before it had loaded. A copy of a module takes 10 to 20 milliseconds, and loading takes 500.

The rest is what [[proof-loads-what-it-mentions]] describes: before the first question, 1.4 seconds go to opening 758 modules.

**Done when** `heather run` takes less than 2 seconds again.
