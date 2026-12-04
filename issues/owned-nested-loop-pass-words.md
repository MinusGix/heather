---
title: owned fn: a loop inside another's pass loses the outer words it does not carry
status: closed
labels: [ownership,loops,placement,bytes-level]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-04
---

A loop written inside another loop's pass (a `for` inside a `for`) is
reflected and placed (the inner loop's function is inlined into the outer
pass as a `bytes_level::Loop`), but the register plan refuses it whenever
the outer pass reads, after the inner loop, a word the inner loop does not
carry. The bytes level's `Loop` lowering (`File::plain_entry`,
`Emitted::plain_close`, bytes_level_lower.hthr) knows only the loop's
outputs after it, and frame slots (`top_whole`'s stores and reloads) exist
at a routine's top level only, so inside a pass such a word is lost:

    owned fn na(buf: &mut List<u8>, total: u64) → u64 {
        let mut out: u64 = 0;
        let places: u64 = 20;
        for i in 0..places {
            let mut p: u64 = 1;
            for _j in 0..(19 - i) { p := p * 10; }
            buf[out.toNat()] := 48;
            out := out + p;      // `out` (16) read after the inner loop
        }
        out
    }

refused with "node `71 = add64 16, 36`: … no register holds what it
reads: 16". The inner loop does carry `out` as state (its captures go
round unchanged), but the outer pass reads the value from before the loop,
not the loop's output for it; and words the inner loop does not capture
(the buffer's view) are not carried at all.

Options:

- placement threads every word the caller reads after an inlined loop
  through the loop's state (pass-through state, the outputs rebinding the
  caller's variables): `Callee::Inline` in placement.hthr and its proofs
  (placement_inline.hthr);
- or the reflector makes the inner loop's function return its captures
  and rebinds the caller's locals to them, so nothing from before is read
  after (the buffer as a written parameter);
- or the bytes level gives a pass frame slots too.

`wc_c` (examples/owned-native/filters.hthr) writes its decimal digits
with three loops in a row instead of nested ones for this reason.

## Log

- 2026-12-04: No longer reproduces on master (00e8693): the issue's `na` places, plans, lowers and runs natively to 11111111111111111111 (exit 199). The inner loop's call no longer captures `out`, and the planner stores and reloads the words read after a loop around it (8723e07, `plan_loop_crossed`, which covers a loop inside a pass as well as at a routine's top), so the outer pass's read of `out` and the buffer's view survive the inner loop without pass-through state in `Callee::Inline` (placement_inline.hthr untouched). Pinned by owned_word_state_tests.hthr §2 (`places`: checked, placed, run with its buffer) and examples/owned-native/kernels.hthr `places`, compiled certified in crates/cli/tests/native_owned.rs.
