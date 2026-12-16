---
title: Applying wait_hex to escape_extend overflows the checker stack
status: open
labels: [tactics,crash]
area: tactics
milestone: [tac-general]
created: 2026-12-16
updated: 2026-12-16
---

The crash also occurs with ordinary `apply`, independently of any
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
expected refusal. With `escape_extend(0, b)` the checker aborts instead.

The checked [escape_range](../lib/lang/lexer/lexer_escape_preservation.hthr)
specializes the two hex contracts to the digit and low-byte expressions.
To reproduce, remove the local `high` binding from that theorem, keep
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

The exact phase of the overflow still needs isolation. The checker
should either build the proof or report the failed application or budget
without aborting. Keep the specialized version as a positive control.
