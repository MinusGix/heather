---
title: The x86 hardware check reports differences on a processor without AVX-512
status: open
labels: [x86,tooling]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`scripts/rattle-import/hardware.py` has only been run on a machine with AVX-512
([the results](../docs/native/rattle-x86-port.md)). On a Ryzen 7 5700X, a Zen 3,
`run --count 200 --chip zen3` reports 206 of 209 cases as "differs" and 3 as
undecided. The same measurements give the same output at `58c8ca941`, before the
constructors were renamed.

Only these values differ. The processor's side is always 0:

- **Vector registers 16 to 31** (37 to 52 in the output), in all 206 cases. The
  processor doesn't have them, but `observed` always compares 32 registers of 512
  bits, and the model keeps the random values that they started with.
- **The last x87 opcode and the two x87 pointers** (72 to 74), in 17 cases. AMD
  processors save these only while an x87 exception is pending, which is probably
  the reason. The model already says so for AMD: Sequent's recordings on AMD processors have both
  forms, and it agrees with all of them. `FXSAVE` leaves the pointers out unless an
  exception is pending, and `FNSTENV` writes them. So the check probably reads an image of the first
  form and compares it with the state behind the second. That hasn't been tested.

So no other compared register differed in these cases, but none of them counts as
agreeing either.

See [[x86-flags-vendor-defined]] for other differences between vendors.

- [ ] Take the number and width of the vector registers from CPUID.
- [ ] Read the x87 opcode and pointers on AMD in a way that shows them, or leave them out.
- [ ] Say so if `target/release/examples/evaluate` isn't built. Now every case is
      "undecided" without a reason.
