---
title: Applying wait_hex to escape_extend overflows the checker stack
status: closed
labels: [tactics,crash]
area: tactics
milestone: [tac-general]
created: 2026-12-16
updated: 2026-12-16
---

The crash also occurred with ordinary `apply`, independently of any
path splitting. This is the smaller failing theorem from the isolation
test.

```heather
import bitvec;
import bool;
import nat;
import lexer_escape;
import lexer_escape_state;
import lexer_escape_range;
import tactic;

theorem first(bytes: Bool, b: u64): SafeStep(bytes, escape_extend(0, b)) {
    by apply(wait_hex, assumption())
}
```

The conclusion of `wait_hex` has a different form. This candidate should
be rejected cleanly, allowing a subsequent tactic to try another rule.
Applying the same rule to `SafeStep(bytes, UNICODE_FIRST)` yields the
expected refusal. With `escape_extend(0, b)` the checker aborted instead.

The original [escape_range](../lib/lang/lexer/lexer_escape_preservation.hthr)
specialized the two hex contracts to the digit and low-byte expressions.
To reproduce on that revision, remove the local `high` binding, keep
`low`, and use the following final expression.

```heather
by split_path(lex_escape_step(s, b),
    path_rules([safe_error, initial, wait_hex, low, brace, first, finish, more]), budget := 2048)
```

Checking this file with the release CLI on x86-64 Linux stopped with a
stack overflow on `heather-main` at `escape_range`. The wrapper reported
a memory rail at 3.1 GiB of 8 GiB. This also happened when using both
`wait_hex` and `safe_small` in general form at request budgets of 2,048
and 4,096.

Two controls passed with the same checker and budget.

- Move the generic `wait_hex` after all the other rules, so earlier
  matches prevent it from being tried on unrelated leaves.
- Use `wait_hex(bytes, escape_digit(b))` in its original position. Even
  the general `safe_small` works as the final rule in this version.

## Resolution

The failing stack repeated `unify_unfolded` and `unify_tm_in` over
12,000 times. At a head mismatch, the unifier took up to 64 reduction
steps to find a head that the pattern can match. A case stuck on a
neutral scrutinee can expose its arms to inference
([unify-through-match-arms](unify-through-match-arms.md)). The walk
also returned a case when it ran out of steps while still computing
the scrutinee. Each mismatch then started a fresh walk on the same
case, keeping another pair of frames on the stack.

`TermReducts::try_step` lets `AppUnify::next_head` distinguish a stuck
head from an exhausted walk. Only the former exposes the case. The
unit test in [app_unify.rs](../crates/elab/src/app_unify.rs) checks a
short countdown to a local variable, an already stuck case, a guard
that takes more than 64 steps and a countdown beyond the limit.

The old 64-step window was too short on its own. In
[`when_rels_new_holds`](../lib/native/bytes_level/bytes_level_rels.hthr),
inferring the second list of `rels_hold_append` requires reducing
`64.same(64)` before the append becomes visible. The
[small regression](../lib/_tests/std/core/unify_case_guard_tests.hthr)
exercises that inference. The unifier now uses a single bounded
`CaseHead` walk of up to 1,024 steps, subject to the oracle's fuel.
The original `apply` reports the conclusion mismatch and `escape_range`
uses both general contracts with the default path budget.
