---
title: Share order proofs between numbers and open sets
reviewed: 2026-12-23
milestone: math-classes
---
## Done when
One proof about ordering works both for numbers and for open sets ordered by inclusion. You can use it in a topology proof without translating it into a second set of definitions.

## Evidence
The algebra library and the library for locales each define what it means to have an order. Open sets live one level higher in Heather’s type system, so even basic facts get stated twice. Declarations can take a level as a parameter, as `lib/std/category` does.

## Remaining
Try one shared definition on both kinds of example. Find out whether Heather can infer the right types and whether we need a language change to keep the proofs readable.

## Resume
`lib/std/order/order.hthr` has `Preorder` for ordinary types, and `lib/std/topology/locale/frame.hthr` has `Preorder1` for one level higher, with the same two laws. Write one class with the level as a parameter, give it both kinds of instance, and see whether they are found without help. Do that in a small file before attempting a library migration.

## Handoff
See [[order-hierarchy-across-universes]]. Cover the universe of the relation as well as the carrier and the size of joins. Minus wants to review the hierarchy change before merging.
