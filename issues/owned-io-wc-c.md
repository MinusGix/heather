---
title: owned I/O: wc -c is not yet expressible (blockers collected)
status: closed
labels: [ownership,io,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-05
---

`wc -c` as an `owned fn` (count the bytes of standard input, then write
the count in decimal and a newline) is not yet expressible end to end;
examples/owned-native/filters.hthr has `cat` and `untab` and not it.
What it ran into, each tried in a scratch module:

- No division: the decimal digits come from subtracting powers of ten;
  helpers (`pow10`, `digit_at`) are callees (tried before callees were
  spliced; a `&mut` one is reflected per use, [[owned-callees-not-in-program]]),
  and a loop nested in a `while` fails
  in the reflector, so the speller is one phase-merged loop.
- A words-only loop after the counting loop cannot read its total
  ([[owned-steps-loop-captures]]); making every later loop write the buffer
  (so it is lifted) gets past it.
- A buffer write indexed by a loop's own word result (`buf[out] := 10`
  after the speller loop) is refused by the checker ("ownership / aliasing
  check failed", no detail).
- With three loops and the world, the untrusted register planner finds
  no registers for routine 0 (too many values live across the loop calls
  and the system calls; `bytes_level_plan.hthr` keeps sys-crossing values
  out of R8–R10 and RAX/RCX/R11).
- No narrowing conversion (`u64` to `u8`) in the owned arithmetic, so a
  digit is a separate `u8` counter (a loop word).

Wanted: each blocker fixed in its own issue, then `wc_c` in filters.hthr
with a native_owned.rs case.

Blockers: [[owned-callees-not-in-program]], [[owned-steps-loop-captures]],
[[owned-conditional-write-then-use]]; context [[owned-io-level2-world]].

## Log

- 2026-12-03: Two blockers closed: [[owned-callees-not-in-program]] (a `&mut` helper is now called once per call, its result bound) and [[owned-conditional-write-then-use]]. Left: [[owned-steps-loop-captures]], the checker refusal of a write indexed by a loop's word result, the planner's registers, and narrowing.
- 2026-12-03: Landed: `wc_c` in examples/owned-native/filters.hthr, piped in crates/cli/tests/native_owned.rs (empty input, one byte, 10 … 1 234 567 bytes over several reads, a failed write). Per blocker: callees are spliced; loops are inlined; the world is erased (no words); [[owned-steps-loop-captures]] is fixed; `buf[out] := 10` after a loop shifts its index past the loop's locals (owned.hthr `Atom::shift_locs`). The planner no longer folds a constant read after a later loop, and a system call keeps only as many of RAX/RCX/R11 as R8–R10 have room for (bytes_level_lower.hthr `sys_kept`; a word read after it is in the frame). The digits are three loops in a row (no division; a `u8` digit counter): nested loops and nested joins in a pass hit [[owned-nested-loop-pass-words]] and [[bytes-level-plan-nested-join-in-pass]].
- 2026-12-05: Division landed ([[owned-div-rem-and-stack-arrays]]); the digit loops can use % 10 and / 10 once a u64 can be stored as a u8 ([[owned-word-width-casts]]).
