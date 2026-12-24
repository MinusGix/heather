---
title: A compiled function can't use `*` and has little memory
status: closed
labels: [k1,codegen,cli]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`heather new` makes it easy to write a function and run it, and the second or
third function that someone writes stops at one of these. Both are limits of the
C backend (`crates/k1-codegen`). Checking and proving are not affected.

**`*` can't be compiled.** `fn twice(n: Nat) -> Nat { n * 2 }` checks, and
`heather run` and `heather build` refuse it. `*` rests on the sealed arithmetic of
the tactics (`#tactics::#omega`), which has no code, as does most recursion by
`decreases`. Giving the proofs to the backend does not help, because the call to
the sealed multiplication is part of the computation. The likely fix is to
recognise `Nat` multiplication as the backend recognises `-`, `/` and `%`, with
the same check for overflow.

**A built function has 4096 slots.** `fn triangle(n: Nat) -> Nat { match n { Zero
=> 0, Succ(k) => n + triangle(k) } }` in an object from `heather build` answers for
60 and stops the program with SIGILL for 80. `heather run` gives 2^24 slots and
prints a reason, so it answers for 3000. A list fold such as `sum` is compiled to a
loop and has no limit. The slots go to `+`, which is repeated successor unless the
whole function has a shape that the backend knows.

`crates/k1-cli/tests/projects.rs` tests the refusal of `*`. Change it with the fix.
[The native compiler](../docs/native/compiler-design.md) will replace this backend.
What matters until then is that a first project doesn't run into it.

## Log

- 2026-12-24: Closed: merged into [[no-c-in-the-build]]. Both limits are the C backend's, which goes away
- 2026-12-24: The C backend is deleted. `heather new` writes a function on `u64` now, where `*` compiles and there is no such limit on memory
