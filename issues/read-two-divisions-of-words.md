---
title: Reading a division fails where the x86 library gives / another meaning
status: open
labels: [native,reader]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-24
updated: 2026-12-24
---

`x / y` on `BitVec` has two meanings. `std::data::bitvec::div` gives it `BitVec::udiv`, and
`lib/x86/Std/BitVec.hthr` gives it its own `div_nat`. A file that sees the second one can't read a
division:

```
import native::machine::target;   // imports x86::Std::BitVec
import std::word;
import std::data::bitvec::div;
import native::native;
import native::forms;
fn g(x, y: BitVec(32)) → BitVec(32) { x / y }
fn g::native → native::native::Native(g) { by read }
// `read` can't make code for `BCons(31, BitVec::odd_bit(arg1.toNat() / arg2.toNat()), …)`
```

Without the first import, or with `BitVec::udiv(x, y)`, it is read. The two agree except for `y == 0`.
Seen on `claude/optimizer` while its test programs imported the machine stage; not run on `master`.

Either the x86 library uses `BitVec::udiv` too, or a native rule says that `div_nat` is a tested division.
The first leaves one meaning of `/`, which is better.
