---
title: A class literal over many levels is very slow to check
status: closed
labels: [k1,elaborator,performance]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`OrderedField<Rat>` can be written as one literal that gives every field, down to
those of `Setoid`, six classes below. The arena kernel accepts it, but the
reference kernel needs more than 100 million steps, its default limit. With an
instance for `CommRing`, one for `OrderedRing` and one for `OrderedField`, as in
`lib/std/num/rat_field.hthr`, it needs under half a million steps for all three.

Proofs that use the instance pay too. `by ring` at `Rat` took 2 CPU seconds over
the flat literal, and takes no measurable time over the three instances.

A literal for `CommRing`, four levels, is cheap. The cost seems to grow with each
level, since the type of a field names all the parents that the literal has built.

The growth came from the types of the fields. In the laws of a class, `x + y` is
the field `add` of the parent, so after the parent was given as a literal, each
law named that whole literal, and so did each hypothesis of a `λ` that proves
one. The laws of the next class then named a literal with all of those in it. As
a term with sharing this stays small. The reference kernel walks it as a tree.

Now the types of later fields say what the literal gives, `radd(x, y)`, and not
the parent (`Arena::supply` in `crates/elab-v2-arena/src/nominal.rs`). One literal
for `OrderedField<Rat>` costs the reference kernel no more than three instances,
and `by ring` at `Rat` no more either. `lib/std/num/rat_field.hthr` is one literal
again, and the corpus test `analysis` has it checked by the reference kernel.
