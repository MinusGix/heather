# Categories and groupoids in K1

Import `std::category` for the library or a module such as
`std::category::yoneda` for a smaller dependency graph.

```heather
import std::category;

theorem twice_around():
    BZ2().eqv(Triv,Triv,BZ2().comp(Triv,Triv,Triv,BZ2::loop(),BZ2::loop()),BZ2().ident(Triv)) {
    BZ2::groupoid().inv_retr(Triv,Triv,BZ2::loop())
}
```

## Reading the signatures

* `C.comp(x,y,z,f,g)` traverses `f` and then `g`. Functor composition
  and vertical composition use the same order. The left unit inserts
  the identity at the source. Associativity moves parentheses to the right.
* `C.eqv(x,y,f,g)` is a type of witnesses. Use `C.resp` to compose two
  comparisons, and `C.htrans` to chain comparisons of parallel arrows.
  `hom_setoid(C,x,y)` packages the hom and its relation.
* `Category.[u]` has objects in `Sort(u)` and small homs and relations.
  `SetoidCat()` lives at object level 1. Its arrows are `SMap` records,
  compared pointwise in the target setoid. `TypeCat()` uses small types,
  ordinary functions and pointwise identity.
* `ProdCat` uses small pairs. `Fun(C,D)`, `fully_faithful` and Yoneda take
  a small source. This keeps the family of components of a natural
  transformation in the hom universe. The separate predicates `full`
  and `faithful` support arbitrary object levels.
* `op_op` identifies the object type, hom family, relation, identities and
  composition together as `CatData`. Law proofs stay outside this comparison.
  The functor unit and associativity laws compute on objects and compare
  arrow images pointwise. `TransEq` compares transformations componentwise.

## Choosing an example

The thin category `discrete(A)` has paths for arrows and relates every pair
of parallel arrows by `Unit`. In `Path::category(A)` the comparison itself
is an identity between paths. Path induction proves the groupoid laws,
without equating arbitrary loops. `BZ2()` has one object, Boolean arrows
and XOR composition. `BZ2::loop_ne_refl` separates the two arrows in this
hom setoid. It makes no claim about nontrivial identity proofs in `Unit`.

`examples.hthr` builds a discrete category on `DataFin(n)` and two views
of naturals. In `NatCat::category()`, arrows witness inequalities. In
`NatCat::delooping()`, numbers are endomorphisms and composition adds them.
`HSetoid::curry_adjunction(A)` exhibits product with a setoid A as the left adjoint
to the representable `hom_from(SetoidCat(),A)`. Evaluation respects a
change of function by pointwise comparison and a change of argument by
the map's respect law.

## Proof guide

| Module | Entry points |
| --- | --- |
| category | `op`, `ProdCat`, `preorder_cat`, `monoid_cat`, `SetoidCat` |
| functor | `comp_functor`, `op_functor`, `prod_functor`, `hom_from`, `hom_to` |
| nat_trans | `vcomp`, whiskering, `hcomp`, `interchange`, `Fun` |
| iso | `Iso::inverse_unique`, `Iso::map`, `Iso::mono`, `Iso::epi`, `NatIso`, `CatEquiv` |
| groupoid | `Path::groupoid`, `Groupoid::product`, `Groupoid::op`, `Groupoid::functor_preserves_inverse` |
| adjunction | `Adjunction::to_hom` and `HomAdj::to_adj` with four componentwise recovery laws, `Adjunction::compose`, `Adjunction::left_unique`, `Adjunction::right_unique` |
| yoneda | `Yoneda::iso` is a setoid isomorphism. Evaluation at the identity and extension along arrows are natural in both variables. `Yoneda::fully_faithful` uses the opposite category. `Yoneda::reflect_iso` recovers an isomorphism from covariant representables. |
| limits | Terminal and initial uniqueness, binary product and coproduct symmetry and associativity, preservation by adjoints, `Equalizer::iso`, `IsPullback::pasting`, `IsPullback::cancel_right` |
| monad | `Monad::of_adjunction`, `Kleisli`, `EMAlgebra`, `EMAlgebra::free`, `EMAlgebra::extend_unit`, `EMAlgebra::extend_restrict`, `OptionMonad::monad`, `ListMonad::monad` |

## Verification

Run from the repository root after building the release CLI.

```sh
target/release/heather check --root lib --cache /tmp/k1-lf-cache --json lib/std/category.hthr
scripts/test -p heather-k1-cli --test library category
```

The test checks the full import closure in the arena, encodes
a single wire artifact and replays it in the reference kernel. It rejects
axioms throughout the graph, including in imports.
