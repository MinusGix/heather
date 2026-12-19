---
title: An arm of a deep match ran another arm's body when both were shared
status: closed
labels: [elaborator,soundness-of-meaning,patterns]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A deep `match` whose arms overlap ran the wrong arm at some values. The
kernel accepted the function, and it computed something other than what
its text says:

```
inductive K { A, B, C, D }

fn two(x: K, y: K) → Nat {
    match Pair(x, y) {
        Pair(A, _) => 1,
        Pair(_, A) => 2,
        Pair(D, _) => 4,
        Pair(_, _) => 5,
    }
}
```

`two(D, A)` was 4 and `two(C, A)` was 5. The second arm matches both, and
first match is the rule
(`docs/language/matching/nested-match-patterns-design.md` §3.3), so both
are 2. Nothing was reported: no warning, no unreachable arm.

Met in the copy of the x86-64 model ([[rattle-x86-model-adoption]]).
`Exception::escalate` matches on two exception classes with overlapping
arms, and 22 of the results that the Lean source computes for it did not
hold of the copy (`lib/_tests/x86/x86_state_tests.hthr`,
`exception_escalate_*`). The copy's text was the source's, arm for arm.

## Cause

The pattern compiler (`crates/elab/src/patterns.rs`) turns a deep match
into one nested `match` per column. A body that lands in more than one
leaf and binds nothing is elaborated once and parked in an alias (§5.2),
and each leaf holds a reference to it by a name built from the arm's
index, `#arm1` for the second arm.

The pass runs again on every level it emits (§9), with the enclosing
level's aliases in scope, and each run numbered its arms from zero. Above,
the `D` level is `match y { A => #arm1, _ => 4 }`. Its `_` arm expands to
three constructors, so the inner run shares its body, as its own arm 1,
under the name `#arm1`. That alias shadows the outer one, and the `A` arm's
reference to the outer second arm now reads the inner `_` body: 4.

The column names (`#p0`, ...) had the same hazard and already start past
every such name in scope. The placeholders did not.

Three things had to hold together, which is why it stayed hidden: an outer
arm shared between two levels, an inner level that shares a body of its
own, and the two having the same index. A match with the wildcard-first
arm first (`Pair(_, A)` as arm 0) passes, because the inner level never
shares its arm 0.

## Fix

Each run numbers its placeholders from `Compile::base`, one past the
highest placeholder among the aliases in scope, and fills only the
placeholders at or above its base. A lower one is an enclosing run's
shared body and stays the reference to it.

`lib/_tests/lang/overlapping_arms_tests.hthr` states four such functions
at every value of their scrutinees (112 theorems; twelve failed before the
fix).

## What it may have touched

A theorem proved about a function compiled this way was proved of what
the function computed, so the kernel's verdicts stand. What could be wrong
is a definition meaning something other than its text. The full library
check after the fix is the test of that: a proof that relied on the wrong
arm fails there.

## Log

- 2026-12-19: Library recheck with the fix (dd39214's build): the full run of `crates/cli/tests/library.rs` lost 11 folders to memory pressure, and those were rerun one at a time with its flags, cap and one kernel worker. Every folder passes but two, and neither failure is the fix's. `lib/_tests/native/bytes_level/bytes_level_levels_tests.hthr:41` (`proposed`, `refl` refused as not convertible) fails the same with fc19428's own compiler and library, so it is on master (`docs/infrastructure/master-failures.json`). `lib/_tests/std/tactic` failed once, at two theorems of `u64_nat_bridge_tests.hthr:63-64` (`cs_grind` not proved), and passed on two reruns, one with a fresh cache and with the same warm cache and binary; the file alone passes with the fix and without it. No proof in the library relied on the wrong arm.
