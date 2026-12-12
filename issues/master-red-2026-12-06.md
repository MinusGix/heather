---
title: Master red 2026-12-06 — library.rs every_library_module_checks
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-06
updated: 2026-12-12
---

Nightly sentinel on master `4abdc7f37` (Merge pull request #936).

Suite line: `== suite: 4310 passed, 1 failed, 3 ignored ==` in 1531 s (fresh box, exact images).
(An earlier run of the same head, whose bisect was cut off by the background time limit, read `== suite: 4329 passed, 1 failed, 3 ignored ==`; same single failure.)

## Failing targets

- `crates/cli/tests/library.rs` (`every_library_module_checks`)

Failure from `target/sentinel/suite.log`:

```
build: real_log_tests (failed):
error: this declaration is refused, but not as `expect-error: this has type `exp(log_rat(1, omega)) ≈ 1`, but `exp(log_rat(1, omega)) ≈ 2` is expected here` says; the refusal was:
44:5: the kernel rejected `exp_log_one_wrong`: OutOfFuel. Deciding whether this, of type `(x: Nat) -> Exists<…>(λ (y: Nat) => (z: Nat) -> y <= z -> abs(at(exp(log_rat(1, omega)), z) - at(1, z)) <= inv_succ(x))`, has the type `(x: Nat) -> Exists<…>(λ (y: Nat) => (z: Nat) -> y <= z -> abs(at(exp(log_rat(1, omega)), z) - at(2, z)) <= inv_succ(x))` expected here, which differs at `1` against `2`; with 8 times the budget the kernel computes both sides and finds them different: the claim is false
  --> lib/_tests/std/analysis/real/real_log_tests.hthr:44:5
   |
44 |     CReal::exp_log_rat(1, omega)
lib/_tests/std/analysis/real/real_log_tests.hthr: 1 error
```

## Bisect

First failing commit since the last green run (c20d70183960), per `target/sentinel/report.md`:

- `crates/cli/tests/library.rs`: 97c0357a9 perf(kernel): iterate AffineTree directly in Numeral arithmetic with O(leaves) cycle-skipping (5.9x on exp_one_64)

That commit entered master through the merge of PR #926 (`4ca9a1963`, the earliest merge on the first-parent ancestry path containing it); the commit itself has no PR number in its subject.

The report also notes: relocation audit from c20d70183960 failed to run a library check (`target/sentinel/relocation-audit/check.log`: `module `bool` is in two search directories … remove one copy or drop one `-L``).

## Assessment

One cause: a single failing target with a single failing test file (`real_log_tests.hthr`), and the bisect names one commit. The log shows the `expect-error` declaration hit `OutOfFuel` (refusal text differs from the expected message) rather than the expected mismatch; I have not investigated why beyond that.

## Log

- 2026-12-06: Also red here (cloud box, `scripts/test --pr` and alone, at master `0b2260c` sources too): `crates/cli/tests/native_owned.rs` `owned_nested_loops_compile_certify_and_run` — `compile-owned … lex_tokens --report --run` aborts with `memory allocation of 1610612736 bytes failed` in the untrusted evaluator (`heather_run::alloc_thunk` growing its state vector, crates/run/src/lib.rs:665, under `eval_loop`). Not seen by the 4abdc7f sentinel, so likely past the address-space rail only on this box (or new since #937); found while verifying the arena EndToEnd round (issues/owned-fresh-arena-end-to-end.md), which does not touch it.
- 2026-12-12: 2026-12-12 cloud box: `native_linked.rs` `linked_exports_are_what_the_compiler_emits` fails the same way: `compile-owned lib/native/solver/cutsat_native.hthr cutsat_solve` aborts (`memory allocation of 1610612736 bytes failed`) in a plain `scripts/test` on `claude/modest-albattani-vjzx6p` 801f00f, and alone. Not that round's change: under the test's 6 GiB address-space rail from a cold cache it aborts at 801f00f (peak RSS 3.2 GiB, a 384 MiB allocation refused) and at its parent eab1e6e (2.6 GiB, 768 MiB refused). The size refused varies run to run, so it is at the rail's edge; it passed in a plain `scripts/test` at 8242d54 the same day.
