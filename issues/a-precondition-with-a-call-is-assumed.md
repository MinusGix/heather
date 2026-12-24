---
title: An exported function assumes a precondition that calls a function, and its test expects a check
status: open
labels: [k1,native,testing]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Two tests fail on `claude/next` at `40ae903e1`, found while checking another branch on top of it.

**1.** `preconditions_are_tested_before_anything_else` (`crates/k1-cli/tests/objects.rs`): `halved(9) goes on`.

```heather
fn halved(n: u64, h: even(n) == true) → u64 { if even(n / 2) { n / 2 } else { n / 2 + 1 } }
```

`heather build --export halved` writes in the header that `h: even(n) == true` is *assumed about the
caller, who has no proof of it*, and the machine code has no test of it. The caller is told, so this is
not a hidden hole. But the test wants the function to stop, as it does for `i < len(xs)`. `even` has
native code of its own (`register native`), and `halved` calls it further down, so the test at the
start could call it too. The tests of preconditions and the tables of constants came from two branches,
and the merge may have lost the calls.

**2.** `full_core` (`crates/k1-corpus/tests/full_core.rs`) writes down how many declarations each file of
`std::core` has. `std::core::loop` has 117 and 77 now, and the test says 116 and 76.

## Log

- 2026-12-24: seen with gcc 13.3.0. Both tests were run on unmodified `40ae903e1` and fail there too.
