---
title: Reduce per-byte guard and dispatch work in the linked scanner
status: open
labels: [native,lexer,perf]
area: heather-in-heather
milestone: [self-lexer]
created: 2026-12-16
updated: 2026-12-16
---

The [paired lexer profile](../perf/bench/lexer.md) for [[self-lexer-linked]]
puts 24.76% of linked instructions in the scan_from loop itself. Its
17-instruction guard accounts for 1,711,864,351 instructions. The byte
read repeats a bound already tested in the loop and masks a zero-extended
byte with two shifts. The measured ranges distinguish the loop from the
nearby public scan_accept label.

Start with the compiler's handling of compound guards in
lib/lang/lexer/lexer_span.hthr:161 @ d6368e318. Try branching on the
comparisons directly and transporting the in-bounds fact into scan_at.
Measure dispatch separately. Preserve the proofs for stopping on END,
DEAD and FAIL, including the last accepted position.

## Done when

The regenerated certified program reduces instructions per source byte
on the same library with unchanged lexer results and zero fallbacks.
Record the new full and prefix medians with scripts/bench-native --lexer
and rerun the linked scanner differential tests before considering a
change to the default.
