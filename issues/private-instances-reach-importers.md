---
title: A private instance is used by files that import the module
status: open
labels: [bug, modules, classes, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`priv` on a function, a struct or an inductive type hides it from files that import the module. On an
instance it hides only the name. The importer still gets the instance:

```heather
// c.hthr
class C<A> { c: A → Nat }
priv inst fn hid() → C<Nat> { C { c: λ x => 7 } }
fn use<A: C>(a: A) → Nat { A.c(a) }

// d.hthr
import c;
fn t() → Nat { use(3) }        // checks, with `hid`
```

Tried on 2026-12-24. The importer's goals even show the hidden name: `left: c::hid.c(3)`. It reaches a file that only
imports a module that exports `c` again. A private operator behaves the same: after
`priv fn vadd as ^(a: V, b: Nat) → V { … }`, an importer can write `a ^ 3`.

Someone writes `priv` because an instance is a local choice, such as an order that suits one proof. Then it
can change what a word means in a file that never asked for it. An importer's own instance for the same
type does win over it.

`docs/language/modules-design.md` (the section about `priv` and `pkg`) says what was decided: a private instance is seen only in its own
module, by direct and indirect importers alike not at all. Public functions of the module may use it inside. The previous
toolchain did this, for `priv` on operators and other registrations too, and tested it (`git show
legacy-final-2026-12:crates/elab/tests/scoped_registries.rs`, from line 377).

`docs/kernel/k1-language-cut-list.md` drops `pkg`, not `priv`. The names that a module hides are in `private` in
`crates/k1-modules/src/lib.rs`. What importers take over from a module's register of instances doesn't ask for it.

`priv class` is refused by the parser: "expected declaration after modifier, found `class`".

## Done when

- `d.hthr` above is refused with "no instance", and the message may say that a private one exists.
- The same holds for a private operator, a `register` line and a coercion, also through a second module that exports the first again.
- A test for each, with a file that uses its own private instance as the control.
- `priv class` works or is refused with a reason.
