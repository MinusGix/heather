---
title: Each thread that checks a file with rules checks every rule again
status: closed
labels: [elaborator,perf,native]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Several threads can check one module (`crates/k1-modules/src/together.rs`). They share out its theorems, and each of them makes every definition by itself.

`rule theorem T` declares `T`, and a definition `T::rules` with the rule in it. Its proof is a part of that definition, so all threads check it. For `lib/native/optimize/standard.hthr`, with 62 rules, that is about 2 of 6 seconds on one
thread. With four threads the file takes 9.5 s of processor time and 3 s on the clock. It only costs time that nobody else needed, since a thread helps only if it has nothing else to do.

**What to do.** Let `T::rules` hold the two sides and the conditions, and put the proof into a theorem of its own, which one thread proves for all. `crates/elab-v2-arena/src/tactics/read/rule.rs` makes it as the last field of `Equation::stated`. Then
code that only uses the rules doesn't load their proofs either. The cost of one rule is 5 to 20 ms for each width, by its size, and doesn't grow with the number of rules.

See [[optimizer-rules-as-theorems]].

**Done on 2026-12-24:** `rule theorem T` declares `T::sides`, which is data, and the theorem `T::right`. `T::rules` puts them together. The file takes as much processor time as before, since each rule is read twice now, but builds don't load the proofs.
