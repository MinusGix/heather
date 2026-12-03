---
title: A lifted owned loop takes its function's words and its own: an eight-word function cannot loop
status: closed
labels: [ownership,placement,native,bytes-level]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-03
---

Found driving `heather compile-owned` (docs/native/owned-native-cli.md) on
`axpy` (examples/owned-native/kernels.hthr):

    owned fn axpy(dst: &mut List<u64>, xs: List<u64>, ys: List<u64>, a, n: u64) {
        for i in 0..n { dst[i.toNat()] := a * xs.nth(i.toNat()).unwrap_or(0) + ys.nth(i.toNat()).unwrap_or(0); }
    }

The function takes eight words (three sequences, two words), which the
bytes level passes (`parameter_registers()`: six registers, two on the
stack). Its lifted loop `axpy#run` takes those eight and its counter, nine,
and `Routine::plan` cannot give a ninth word a register (`input_file`
over `parameter_registers()`), so the whole program is refused at the
plan. The same body without the loop (`axpy_at`) compiles and runs.

Options:

- the lifted loop takes only the words its body reads (`n`'s length words
  of `xs` and `ys` are dead here: the loop reads elements, never lengths);
- or the bytes level passes words past eight on the stack, as FunctionIR's
  calls do past six (issues/function-call-past-six-words.md);
- or the loop is placed as a `bytes_level::Loop` in its function rather
  than a routine of its own, its state the counter alone.

`compile-owned` names the refusal ("its function 1 … takes 9 words, and
the bytes level passes at most eight"), so this is a capability gap, not a
confusing diagnostic.

## Log

- 2026-12-03: Fixed by the first option, after placement: `owned::place_program` is `place` then `trim_words` (lib/lang/ownership/placement_trim.hthr). A loop routine (`Func::place`'s shape for a function with a `Jump`) of more than eight words drops each parameter word its pass reads only as the carry into its own next-state slot, whose output the routine does not answer; every call of it stops passing that word. axpy's loop drops its three buffers' length words (9 → 6) and compiles: `lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr` §2 (`axpy_widths` = [8, 6], `axpy_untrimmed` pins `place`'s nine, runs, lowers) and `crates/cli/tests/native_owned.rs` (`--report` cases and the C link sweep). A program whose routines all take eight words or fewer is `place`'s exactly (`sum_sq_untrimmed`), so nothing `place`'s proofs cover changes; the trim itself is not yet proved to refine (it only drops words never read), which the end-to-end composition (issues/compile-owned-end-to-end-certificate.md) will owe for a trimmed program. A loop that does read nine words (all its lengths, say) is still refused at the plan.
- 2026-12-03: axpy compiles and runs, but its certificate runs out of kernel fuel (as does scale_add's, five routines): [[compile-owned-certificate-fuel]]. crates/cli/tests/native_owned.rs compiles both with `--no-certify` until the certificate stages by routine.
- 2026-12-03: Superseded 2026-12-03: placement no longer gives a loop a routine at all. `place` inlines each call of a loop function into its caller's routine as a `bytes_level::Loop` (`Callee::Inline`, `Func::place_at` from the call site's next id; placement.hthr), so a loop passes no words and axpy's loop is part of axpy's own eight-word routine. placement_trim.hthr and its `trim_words` are gone, and `owned::place_program` is `place` (an entry that is itself a loop goes behind `owned::loop_entry`). `axpy_widths` is now [8, 0] (the loop's slot is a stub).
