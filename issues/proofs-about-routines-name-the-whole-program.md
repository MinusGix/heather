---
title: The proof about each routine names the whole program, so every edit proves all of them again
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

`heather build` proves a theorem for each routine:

```heather
theorem made_3: Native::made(Native::Optimize::in_program(rules, Native::routines(all)), others, all.entrances, Native::layout_in(true, all), routine_3) = true { … }
```

`all` has the code and the place of every routine. So after any change each of these says something new, and the kernel runs the compiler for all 15 routines of the
`cat` in `crates/k1-cli/tests/executables_with_files.rs`: 8 CPU seconds, about 3 s on four cores. Since 2026-12-25 the *answers* don't have this problem, because
`Native::outcome` compiles a routine by itself and the build links them ([compiler-design.md](../docs/native/compiler-design.md)).

## Wanted

The same split in the proofs:

- A theorem about a routine by itself: the compiler makes this code, with these places left open, if the routines that it calls have these facts. It names only those.
- A cheap theorem about the program: its bytes are those codes with the places filled in, and each routine has the facts that the others assume.

The first kind can be kept in the cache like any theorem. An edit of `main` would then need the first for `main` and the second, and two programs with `Output::write` would share its proof.

## Done when

After a change in `main` of `cat`, the kernel runs the compiler for the proof about `main`, and about no other routine.
