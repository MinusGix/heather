---
title: Show me why my proof failed
reviewed: 2026-12-23
milestone: tac-general
---
## Done when
If I forgot to say two buffers can’t overlap, Heather can show me two ranges that do. If Heather simply ran out of ideas, it tells me where it got stuck.

## Evidence
`omega` and `bv_decide` print numbers that make a false claim false. Other tactics leave you to work backwards from the last goal. Heather no longer has a tactic about two ranges of memory. The new compiler's machine views state such facts, but have no messages of their own.

## Remaining
Try the same approach on overlapping memory and on a missing case in a proof. Check each example against the original claim before showing it.

## Resume
Start with a missing case, which needs no memory: a `match` proof where one constructor fails. Compare what `grind`, `simp` and `omega` say, and make one of them name the constructor and the values. Then take two ranges in `lib/native/machine`, drop the premise that keeps them apart, and ask `omega` for an overlapping pair.

## Handoff
See [[tactics-differential-counterexample-diagnostics]]. Counterexamples come from `crates/k1-omega/src/lib.rs` (numbers) and `crates/elab-v2-arena/src/tactics/bv` (words). `crates/k1-cli/tests/diagnostics.rs` tests the messages. Search for an example only after a failure, never on the way to a success.
