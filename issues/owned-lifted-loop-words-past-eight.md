---
title: A lifted owned loop takes its function's words and its own: an eight-word function cannot loop
status: open
labels: [ownership,placement,native,bytes-level]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-02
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
