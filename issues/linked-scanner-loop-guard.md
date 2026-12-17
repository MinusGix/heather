---
title: Reduce per-byte guard and dispatch work in the linked scanner
status: open
labels: [native,lexer,perf]
area: heather-in-heather
milestone: [self-lexer]
created: 2026-12-16
updated: 2026-12-17
---

The original [paired lexer profile](../perf/bench/lexer.md#original-profile-on-2026-12-16) for [[self-lexer-linked]]
puts 24.76% of linked instructions in the scan_from loop itself. Its
17-instruction guard accounts for 1,711,864,351 instructions. In that build the byte
read repeats a bound already tested in the loop and masks a zero-extended
byte with two shifts. The measured ranges distinguish the loop from the
nearby public scan_accept label.

[Checked narrowing](../docs/native/optimizer-design.md#checked-narrowing-in-shared-lowering)
has removed both shifts from the indexed byte load. The certified
`scan_token` program shrank from 10,181 to 10,173 bytes. The length
comparison in the reader and the compound loop guard remain.
The [paired comparison](../perf/bench/lexer.md#checked-narrowing-on-2026-12-17)
fell from 305.89 to 303.13 instructions per byte with zero fallbacks.

Next, address the compiler's handling of compound guards in
lib/lang/lexer/lexer_span.hthr:161 @ d6368e318. Try branching on the
comparisons directly and transporting the in-bounds fact into scan_at.
Measure dispatch separately. Preserve the proofs for stopping on END,
DEAD and FAIL, including the last accepted position.

The [optimizer walkthrough](../docs/native/optimizer-design.md#worked-example-for-the-scanner-guard)
traces the guard through FunctionIR and the checked lowering. Inlining
`scan_step` grows `scan_at` from size 8 to 43, beyond the usual limit of
40. This explains the surviving call in the runtime pipeline. Prefer
developing new branch reasoning in [bytes-level replay](../docs/native/optimizer-design.md#contextual-reasoning-and-effects)
and compound instruction selection in shared lowering. The runtime
scanner will only inherit changes on its compilation path.

## Done when

The regenerated certified program simplifies the guard or removes the
repeated bounds check and reduces instructions per source byte
on the same library with unchanged lexer results and zero fallbacks.
Record the new full and prefix medians with scripts/bench-native --lexer
and rerun the linked scanner differential tests before considering a
change to the default.
