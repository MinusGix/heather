---
title: owned fn: elaboration grows superlinearly in a loop body's statements (12 writes exhaust 8 GiB)
status: closed
labels: [ownership,performance]
area: heather-in-heather
created: 2026-12-03
updated: 2026-12-03
---

Elaborating an `owned fn` whose loop body is a run of independent
read-modify-writes grows much faster than the body: for

```
owned fn wide(w: &mut List<u64>, n: u64) {
    for i in 0..n {
        w[0] := w.nth(0).unwrap_or(0) + i;
        w[1] := w.nth(1).unwrap_or(0) + i;
        …   // m such statements
    }
}
```

the declaration's kernel steps (`heather check --timings`, the `owned fn`'s
own item) measured, with `m` statements: 2 → about 1.0M, 4 → about 1.0M,
6 → about 3.1M, 8 → about 11M, 12 → the 8 GiB rail (`memory allocation
failed`) before `compile-owned` is reached. No `let` is shared here (unlike
[[owned-reflector-let-sharing]]); each statement reads the list the
previous one wrote, so the list's value term may be what grows (each
`w.nth(j)` spells the list after every earlier write).

Found while stress-testing staged `compile-owned` certificates
([[compile-owned-certificate-fuel]]): the certificate side now states a
long routine a part at a time, so the program sizes it can certify are
bounded by what an `owned fn` can elaborate, i.e. by this. SHA-256's
`schedule` (one step per pass) elaborates; four steps per pass do not.

Wanted: the generated checks (`::checked`, `::placed`) and the reflected
program linear in the body, or a measured explanation of where the growth
is and a workaround in `docs/proof-patterns.md`.

## Log

- 2026-12-03: Closed. Root cause was in kernel value evaluation and conversion
  (`crates/kernel/src/value.rs`, `eval.rs`, `conv.rs`, `conv/dom/values.rs`):
  each `w[j] := w.nth(j).unwrap_or(0) + i;` references the previous list value
  twice, forming an `m`-node `Rc<Term>` DAG (`2^m` tree size) in the loop's
  synthesized unfolding theorem (even for plain non-`owned` functions, and on
  the RHS of `owned fn` loop unfolding theorems where `let_redexes` is disabled
  for `DeclKind::Theorem`). `Eval` allocated a fresh `TmClo` on every AST visit
  of an `Rc`-shared node and wrapped `Term::Var` arguments in fresh indirection
  closures instead of reusing the bound redex closure, turning the `m`-node DAG
  into a `2^m` evaluation and conversion walk that exhausted `Arena<ElimNode>`
  at `m = 16`.
  Fixed by interning `Rc`-shared compound closures (`Rc::strong_count > 1`) per
  `(scope_id, env.ident(), Rc::as_ptr(body))` in `ValueArena::tm_syn` (with
  `scope_id` bumped per `Γ`/`Ψ` branch in `conv::Env` and passed to `Eval` so
  unrelated binder branches never alias) and reusing non-`Val` bound closures
  directly for `Term::Var` application arguments in `ValueArena::tm_arg`.
  Release measurements for `owned fn wide` (`::checked` + `::placed`):
  - Before: `m = 14` 3.34s / 905 MiB; `m = 16` OOM (>4 GiB).
  - After: `m = 16` 1.21s / 78 MiB, `m = 32` 2.07s / 133 MiB, `m = 48` 3.16s / 213 MiB, `m = 64` 4.24s / 264 MiB (linear `O(m)`).
  Regression tests added in `crates/kernel/src/conv/dom/values.rs` and
  `lib/_tests/lang/ownership/owned_let_binders_tests.hthr`.
