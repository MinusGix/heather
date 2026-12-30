---
title: Give the small kernel a factor for seven_divides
status: closed
labels: [library,kernel,performance]
area: kernel
milestone: [none]
created: 2026-12-30
updated: 2026-12-30
---

JavaScript's BigInt remainder law compares signed division to Euclidean
division. Replaying its imports at default fuel stopped in the standard
library example `seven_divides`. The proof was already on the list in
`crates/k1-cli/tests/unfinished/std.txt`.

## 🔴 ALSO FAILING ON MASTER

**1 reference replay failure** on clean master `026547ebf5ef9b10a616513af2ef62ca87de83fc`.
Use
`heather wire lib/std/number/divides.hthr -o target/divides.k1` and then
`heather replay --json target/divides.k1`. The reference kernel exhausted
100 million steps on global 3316. The other 3,341 declarations finished.
The arena accepted the entire file.

## Resolution

Keep the example `7 ∣ 1001` and supply the witness 143 to `Divides::of`.
Checking the multiplication costs 11,237 reference steps in a focused
replay. Both Rust kernels and the Lean checker accepted the full file.
