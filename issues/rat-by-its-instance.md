---
title: Fractions: prove what the instance needs, and the rest by ring
status: open
labels: [library,names]
area: mathematics
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/num/rat.hthr` has 1,362 lines, and nearly all are proofs like this one:

```heather
theorem radd_left_comm(x, y, z: Rat): rSame(radd(x, radd(y, z)), radd(y, radd(x, z))) = same_trans(radd(x, radd(y, z)), radd(radd(x, y), z), …);
```

It should be:

```heather
theorem add_left_comm(x, y, z: ℚ): x + (y + z) ≈ y + (x + z) { by ring }
```

and then it needn't be there at all. `Rat::field` in `lib/std/num/rat/field.hthr` is an instance of `OrderedField`, so `ring`, `linarith` and all theorems about ordered fields know
fractions. But it stands *after* `rat.hthr`, and is made from what is proved there.

## The way

1. Find what `Rat::field` needs. Only that stays by hand, with `+`, `*`, `≈` and `<=` for `radd`, `rmul`, `rSame` and `rLe`, in a namespace `Rat`.
2. Everything else moves behind the instance. What is true in every ordered field is deleted, and its users take the general theorem. The rest is proved by `ring` and `linarith`.
3. `lib/std/num/creal_lipschitz.hthr` and the files on floats use the old names most, so they come next.

Seven files import `rat.hthr` directly. One of them is `tactic/arith/norm_num.hthr`, so `norm_num` has to keep working on the way.

Minus, 2026-12-24: "Needs mass work of using proper instances, proper symbols, sane scopes/namespaces/etc, and more."

## Done when

No name in `rat.hthr` starts with `r` for "rational", nothing there is true in every ordered field and proved again, and no proof names both ends of a step.
