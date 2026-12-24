---
title: A `_` that is found wrongly is reported by the kernel, for the whole theorem
status: open
labels: [elaborator, diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

    import std::data::uf::cc::undo;

    theorem close<R>(s: IncrementalCC<R>, derive: CCCong → R):
        cc_history(cc_rounds_by(Succ(s.uf().n), cc_step(derive), s)) = cc_history(s)
    { IncrementalCC::history_rounds(_, derive, s) }

says `error: type mismatch` and underlines the theorem's first line. With
`Succ(s.uf().n)` in the place of `_` it checks.

So the elaborator finds something for `_` and accepts the term, and then the
kernel refuses it. That is safe, but two things are wrong:

- The value of `_` can be read off: it is the first argument of `cc_rounds_by`.
- The message has no place and no types. Inside a `match` with nine arms it took
  leaving out one arm after the other to find the call
  (`CCRun::history` in `lib/std/data/uf/cc/undo.hthr`).

Three smaller versions of the same shape, on numbers and on a structure with a
list, check. The difference isn't known.
[A proposition that reaches the kernel](prop-in-bool-position-reaches-kernel.md)
has the same symptom from another cause.
