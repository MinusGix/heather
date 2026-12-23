---
title: A class literal over many levels is very slow to check
status: open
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

- [ ] Find where the growth comes from.
- [ ] A literal that gives inherited fields could declare its parents as
  definitions of their own.
