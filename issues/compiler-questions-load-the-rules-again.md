---
title: Each question to the compiler loads again what the one before it had loaded
status: closed
labels: [native,performance,modules]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather run main::sum 10,20,12` took 1.8 seconds at 7dd20fbec. The proved optimizer brought it from 2.8 to 6.1, and it is at 2.8 again since the proofs of its rules are theorems of their own. Four cores, everything in the cache.

Each question to the compiler is a small module that imports it (`Client::elaborate` in `crates/k1-modules/src/lazy.rs`), and a run asks five times and opens one more. Each time all imports that it needs are given to the kernel again. For the first
question these were 5,741, which took 0.41 seconds, and 0.30 of that was for 38 definitions with their proof inside: the `rules` of each `rule theorem` in `lib/native/optimize/standard.hthr`. **Those proofs aren't loaded any more**, which
was more than half of a run, and 40% of a build of five functions (11.4 to 6.8 seconds).

**Done when** `heather run` takes less than 2 seconds again.

**Repaired.** A question starts from what the ones before it have loaded, so the five give 8,903 imports to the kernel, and not 27,984. A run takes 1.7 seconds now, and one that is refused after the first question takes 1.0.
Half a second came from the opening of the modules ([[many-imports-rescope-names]]). `run_loads_an_import_once` in `crates/k1-cli/tests/projects.rs` counts the imports,
and `heather run --timings` shows where the time goes. What is left is in [[proof-loads-what-it-mentions]].
