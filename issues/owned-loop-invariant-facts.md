---
title: owned fn: a while loop's invariant clause is refused (its squashed fact is a lifted-loop parameter the reflector does not take)
status: closed
labels: [ownership,loops,proofs]
area: heather-in-heather
milestone: [nh-ownership,lang-proof-modularity]
created: 2026-12-04
updated: 2026-12-04
---

Met by the union-find behavioral-proof stress test ([[owned-behavioral-proof-ergonomics]], 2026-12-04). A `while … invariant P` in a plain `fn` elaborates (docs/language/loop-combinator-design.md §5), but the same loop in an `owned fn` is refused:

```heather
owned fn count_up(n: u64) → u64 {
    let mut i: u64 = 0;
    while i < n invariant i <= n decreases (n - i).toNat() { i := i + 1; }
    i
}
// error: `owned fn count_up`: its loop, lifted as `count_up::run`, is refused by `owned`:
//   `owned fn count_up::run`: the generator failed: `owned`: parameter 3 has an unsupported type
//   (words, `List<T>`, and records of them are reflected)
```

The lifted loop takes the invariant's squashed proof as a parameter, and the reflector (`owned.hthr`, `reflect_decl_with`'s parameter types) only reflects words, lists and records of them. A squashed fact has no run-time content, so it can be erased from the reflected program (as the `Loop` combinator's state facts are, §2 of the loop design) while staying a parameter of the Heather function that proofs read.

Why it matters: without it a behavioral proof states the loop invariant as premises of a theorem over `f::run` and proves it by `induct f::run(…)` (lib/_tests/lang/ownership/owned_union_find_tests.hthr, `run_spec`), and the loop's `decreases` cannot use any fact the invariant would carry, so `uf_find` needs a fuel counter where `decreases (n - x).toNat()` under `invariant x < parent[x] …` would do.

## Done when
`while … invariant P decreases m` in an `owned fn` checks, places and compiles with `compile-owned` (the fact erased from the reflected loop), and a probe in `lib/_tests/lang/ownership/` reads the invariant at the loop's exit.

## Log

- 2026-12-04: Fixed: the reflector opens a lifted loop's squashed fact parameters (`__invN_k`, `__freeN_k`) and erases them (`open_params_erasing` in lib/lang/ownership/owned.hthr); calls drop the trailing fact arguments. `count_up` (`while i < n invariant i <= n`) and `fill_to` (invariant beside a written buffer) check, place, run and lower; `count_up_run_ends` reads the invariant at the loop's exit (`Squash::recover`) to prove `count_up(n) = n` (lib/_tests/lang/ownership/owned_nested_loops_tests.hthr). `compile-owned` compiles and runs count_up natively (examples/owned-native/nested.hthr).
