---
title: With the x86 model imported, `by omega` doesn't know what `+` on words is
status: open
labels: [tactics]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import x86::Config::Config;

theorem next(t: u64, h: t.toNat() < 7): (t + 1).toNat() = t.toNat() + 1 { by omega }
// error: omega: counterexample to (t + 1).toNat() == t.toNat() + 1 [(t + 1).toNat() = 2, t.toNat() = 0]
```

Without the second import it checks. With it, `BitVec::add(t, 1)` in place of `t + 1` checks too, and `(t + 1).toNat() = BitVec::toNat(BitVec::add(t, BitVec::ofNat(1)))` is `Refl()`. So `+` then goes through an instance that is equal to the usual one, and `omega` takes the sum as something unknown.

A file that has theorems about its own functions *and* about their compiled bytes imports both, since `native::machine::target` imports the model. The counterexample is false, which costs time: it reads as if the theorem were wrong.

*Way around:* keep the arithmetic in a file that doesn't import the machine.

## Done when

The theorem checks with both imports. `omega` could unfold an instance until it finds an operation that it knows.
