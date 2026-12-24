---
title: Give an instance of a class from one of the class it extends
status: open
labels: [language,classes]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

`Field<A>` extends `CommRing<A>` by three fields. With `let R: CommRing<Mod(p)>` at hand, its instance still has to list the other 26:

```heather
Field {
    zero: R.zero,
    one: R.one,
    …
    mul_comm: R.mul_comm,
    inv: …,
    mul_inv: …,
    one_ne_zero: …,
}
```

`Field { ..R, inv: …, mul_inv: …, one_ne_zero: … }` would say it. See `Mod::field` in `lib/std/number/field.hthr`, and `lib/std/num/rat/field.hthr`.

`FieldLaws` in [algebra/field/laws.hthr](../lib/std/algebra/field/laws.hthr) is about the same wish: it has the laws that a new ordered field must prove, and
`FieldLaws::field` lists the whole `OrderedField` once more to add the ones that follow. The real numbers use it. Fields of a class with a default value would make it superfluous.

## Done when

`Mod::field` has four lines.
