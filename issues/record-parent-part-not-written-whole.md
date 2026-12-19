---
title: A record extending another cannot set the extended part as one value
status: open
labels: [frontend,records,ergonomics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A record that extends another has no way to write the part it extends as one
value. `r.Frame()` reads the part back (docs/language/surface-records.md
§6.4), but nothing sets it: neither an update nor a literal accepts the
parent's name.

```heather
record Frame { base: Nat, cached: Bool }
record Page extends Frame { global: Bool }

fn setFrame(p: Page, f: Frame) → Page { p with { Frame = f } }
// error[resolve/unbound]: `Page` has no field `Frame`

fn mkPage(f: Frame) → Page { Page(Frame := f, global := True) }
// error[resolve/unbound]: `Page` has no field `Frame` (it has: base, cached, global)
```

Lean writes both, as `{ leaf with toPhysFrame := frame }` and
`{ toPhysFrame := .typed r base type, global := … }`. The x86-64 model does
it twice in `Machine/Walk` and, through `Processor extends mmu : Mmu`, eight
more times in `Machine/Step`, `Machine/Shootdown`, `Exec/Interp` and `Reset`
(`{ c with mmu := m }`).

What the copy does now: the importer writes the parent's fields one by one,
each read from the value, and binds the value first when it is not a name
(`lib/x86/machine/walk.hthr`, marked with this issue). The copy is longer
than the source there, and a reader has to check that every field of the
parent was listed.

Wanted: in `with { … }` and in a literal or by-name constructor call, the
name of an untagged ancestor stands for all of that ancestor's fields, taken
from one value: `p with { Frame = f }` is `p with { base = f.base, cached =
f.cached }` with `f` evaluated once. Writing the ancestor together with one
of its own fields would be refused as a field given twice. The record already
remembers `ancestors` and `field_owner` (§6.4), which is what the expansion
reads.

## Log
