# The algebra hierarchy: which operations go in the class

Status: agreed and built, 2026-12-22, and split into parts on 2026-12-23. The classes
are in `lib/std/algebra/ring.hthr`, `order.hthr`, `ordered_ring.hthr` and `field.hthr`, and `Rat` and
`Int` are instances (`std::num::rat::field`, `std::num::int::ring`). The older classes over
`RingOps` are gone. Work: `issues/one-algebra-hierarchy.md`.

## The question

The previous library made every operation a parameter of the class:
`Monoid<A>(op)`, `Ring<A>(≈, +, *)`, `OrderedField<A>(≈, <, <=, +, *)`. That was
decided in `docs/language/classes/operation-indexed-classes-design.md`. The
proposal is to put the operations of a ring inside the class, `Ring<A>`. What
would that lose?

## What the previous library shows

Measured at the tag `legacy-final-2026-12`, over `lib/` without its tests.

1. **No type had two rings.** `Nat`, `Int`, `Rat`, `CReal`, `Dyadic`,
   `BitVec(n)` and `Hurwitz<A>` each had one structure with two operations.
2. **Types did have several monoids.** `Bool` had three, `Nat` had `+`, `*` and
   `max`, and `BitVec(n)` had `+` and `umin`. Orders vary too: the order theorems
   take the relation by name, and `List` has one order for each order of its
   elements.
3. **Nobody chose the operations of a ring.** All the headers over `Semiring`
   and above used the symbols, `(≈, +, *)` or `(≈, <, <=, +, *)`. `Monoid(op)`
   named its operation 62 times.
4. **Zero, one and negation were not parameters**, so they had no symbols.
   `K.unit` appeared 315 times, `multiplicative.unit` 619 times and `.inv(`
   about 1,350 times.
5. **Parameters did not fix diamonds.** `OrderedField(≈, <, <=, +, *) +
   CommRingOfInt(≈, +, *)` agrees on every operation, and still had two zeros,
   because zero was a field. The compiler had to make a merged class for each
   such pair. What fixed ordinary diamonds was storing a shared ancestor once.

## A type can have a second ring

It is rare, and it happens in things we want:

- `Bool` with `xor` and `and`, and words with `xor` and carry-less multiplication
- `Int` modulo `n`: the same `+` and `*` with another `≈`
- numbers with `min` and `+`

With the operations in the class, the second ring is a named value, and a
theorem is used at it by name. This was tested on K1:

```
theorem two<K: Ring>(x, y: K): 0 + (x + y) ≈ y + x { … }

theorem named(x, y: Bool): bxor(false, bxor(x, y)) == bxor(y, x) {
    @two(Bool, xorRing, x, y)
}
```

When a second structure is used a lot, it gets a type of its own. That is how
`SInt(n)`, the signed words, already works.

## The decision

**A class owns its operations when a type has one that deserves the symbols. It
takes the operation as a parameter when its theorems are used at several
operations on one type.**

| Operations in the class | Operation or relation as a parameter |
|---|---|
| `Setoid`, `Ring`, `CommRing`, `OrderedRing`, `OrderedField` | `Semigroup(op)`, `Monoid(op)`, `Group(op)` |
| `Zero`, `One`, `Add`, `Neg`, `Mul`, for the symbols | `Preorder(r)`, `PartialOrder(r)`, `Lattice(…)`, `Pcm(…)` |

A ring gives `Monoid<A>(≈, +)` and `Monoid<A>(≈, *)`. So `∑` and `∏` stay one
fold with one set of theorems, and there is no `AddMonoid` beside `Monoid`.
Tested on K1: one theorem about `Monoid(op)` proves both `0 + x ≈ x` and
`1 * x ≈ x` for a ring.

A theorem over `<K: OrderedField>` reads the same in both designs. If this turns
out wrong, the class declarations and the instances change, and most statements
do not.

The classes that a theorem usually asks for form one line, each extending the one
before. Four parts join it from the side:

```
Setoid → Semiring → Ring → CommRing → OrderedRing → OrderedField
              ↑                            ↑
 AddCommMonoid, MulMonoid, Distrib       Order
```

## Parts share one `≈`

`AddCommMonoid`, `MulMonoid`, `Distrib` and `Order` all talk about `≈`. None of them has one
of its own. They say that the type needs one:

```
class Order<A: Setoid> {
    lt as <: A → A → Sort,
    lt_congr: ∀ { x, x2, y, y2: A }, x < y → x ≈ x2 → y ≈ y2 → x2 < y2,
    …
}

class OrderedRing<A> extends CommRing<A>, Order<A> {
    zero_lt_one: (0: A) < 1,
    …
}
```

`OrderedRing` gets its `≈` from `CommRing`, and hands that one to `Order`. So a fact
about the ring fits a theorem about the order, with nothing to convert. This is how
Lean does `IsStrictOrderedRing` over a ring and an order.

- A theorem writes `<K: Order>`. It gets the `Setoid` too, without writing it. With
  `<K: Order + Ring>` the ring gives it.
- An instance is still one flat literal with every field, as for `Rat`.
- Two parents that each *extend* `Setoid` would give two unrelated `≈`. That is an
  error now, and it says to need the `Setoid` instead.
- `calc` joins `<`, `<=` and `≈` steps for any `Order`.

**A whole structure extends, and a part needs.** A part should need little:
`Distrib<A: Setoid + Add + Mul>`, and not `Distrib<A: Semiring>`. What a class needs is written into each use of it, so a
chain of parts that need parts would make big terms.

Before this, the plan was to store each ancestor once and let the compiler define the
parents that overlap. That is more work, and a theorem about such a parent would
speak of `Order.le(…)` where the ring says `K.le`.

A property that only some members have is also a class over a class, such as
`Archimedean<A: OrderedField>`.

## A third option: parameters with defaults

Minus asked about `Ring<A>(≈, +, *)` where the operations can be left out. A
theorem header would be `<K: Ring>` in all the designs, and so would the statement
and the proof. They differ in how a theorem fits a type that has two rings.
Tested on K1 with `Bool`, where `or, and` and `xor, and` are both rings enough for
the test:

| Goal | Operations in the class | Operations as parameters |
|---|---|---|
| `bor(x, y) == bor(y, x)` | found, it is the instance of `Bool` | found from the goal |
| `bxor(x, y) == bxor(y, x)` | refused, name it: `@swap(Bool, xorRing, x, y)` | found from the goal |
| `band(x, y) == band(y, x)` | found, it is the instance of `Bool` | both rings fit, and K1 takes one without saying so |

The third row is the price of parameters. A default would settle it, but then two
rules choose the ring, the goal and the default, and a reader has to know which
one applied. With the operations in the class, the instance of a type *is* the
default, and another ring is always visible as a name. Defaults were also refused
in the operation-indexed design (section 9.2), for hiding which structure was
picked. K1 has no defaults for class parameters today, so they would be new work.

Parameters had one real advantage: a general theorem fitted a goal that names the
function, such as `iadd(x, y) == iadd(y, x)`, and one with the operations in the
class did not, since `x + y` was still waiting for its instance. That is fixed
(`Arena::settle` in `crates/elab-v2-arena/src/calls.rs`). It works for a goal, for
a hypothesis and for `rw`.

### What inferred parameters cost

**Speed is not a reason against them.** Measured on K1: 40 uses of one theorem at
`Pr<Int, Pr<Int, …>>`, CPU seconds for the whole check, about 0.1 of it fixed.

| Depth of the pairs | Operations as parameters | Operations in the class |
|---|---|---|
| 1 | 0.12 | 0.12 |
| 5 | 0.21 | 0.19 |
| 10 | 0.40 | 0.25 |
| 20 | 0.96 | 0.53 |

The operations of a nested type are written into every use, so parameters grow
faster, but at the depths we meet there is no difference. The test under "Cost"
favours parameters, mostly because of a bug.

**The cost is in what the goal does not say.** When no operation in the goal tells
two structures apart, something has to guess. Operations in the class have the
opposite cost: the second structure has to be named even when the goal does say.

That second cost can be removed later. When `?ring.add` meets `bxor`, the
elaborator could look for a ring declared for `bxor`. This is not built. It would
be an addition: existing theorems would not change, and a goal that says nothing
would still get the instance of the type. The first cost can't be removed, only
settled by a default.

So the recommendation stands, for this reason and not because the previous
library had no second ring. That library was young, so it is weak evidence.

## Lessons to keep

- **Laws are stated over `≈`.** Equality is the case where `≈` is `=`, so there
  is one theory and not two.
- **A shared ancestor is stored once.** Now the parts need it and the whole has it.
  The previous compiler built overlapping parents again at each use, and one small
  proof went from 0.7 s to 25 s.
- **An extra property is a class over a class**, not another parent:
  `class Archimedean<A: OrderedField> { … }`, used as
  `<K: OrderedField + Archimedean>`. Both then speak of one set of operations, so
  no merged class is needed. Tested on K1. Completeness is another one.
- **A symbol means what it means at the type of its operands.** Sections used to
  capture `+` for every type. The operators we have now look at the type.
- **`<` comes first, and `<=` is "not greater".** Locatedness is its own property.
  The reciprocal takes a proof. The semiring has laws for cancelling a positive
  factor. These decisions in `ordered-algebra-design.md` and
  `constructive-ordered-field-design.md` stand.
- **A theorem has the name of the weakest class it needs.**
- **The map from the integers is defined from `0`, `1`, `+` and `-`**, and is not a
  field. The map from `Nat` is one since 2026-12-23, so that
  [`2` in a class](../language/class-notation-design.md#numerals) is the `2` of each instance.

## Cost

A small test with 400 theorems of 13 additions and 12 multiplications a side:

- Eight more levels of classes above `Ring` made no difference.
- With the operations in the class it took about 3.0 s, against 0.4 s with
  parameters. In a profile, the elaborator and the kernel were 17% of that. Most
  of the rest copied and freed the syntax tree of the whole file, once for each
  declaration with a class bound (`issues/class-bounds-copy-the-file.md`). The
  comparison has to be repeated after that is fixed.
- A ring of nested pairs, 32 deep in elements, was found in under a second.

## Not settled

- **`ring` for a second structure.** For `a ≡ b (mod n)`, `ring` should take the
  ring from the relation in the goal. It reads a `CommRing` now, so this ring would be
  a named value, and there is no way yet to give it to `ring`.
- **Finding `op` from a goal.** `Monoid` theorems need the operation written,
  `fold(+, xs)`. The previous unifier could often find it. K1 says `no instance`.

## Compared with Lean

Read from Mathlib's source: `Algebra/Ring/Defs.lean`, `Algebra/GroupWithZero/Defs.lean`,
`Algebra/Field/Defs.lean` and `Algebra/Order/Ring/Defs.lean`.

| Lean | Ours |
|---|---|
| `Distrib`: `*` over `+`, both sides | `Distrib` |
| `AddCommMonoid` | `AddCommMonoid` |
| `Monoid`, `MulOneClass` | `MulMonoid` |
| `MulZeroClass`: `0 * x = 0` and `x * 0 = 0` | two laws in `Semiring` |
| `Semiring` extends all of those | `Semiring` extends all three, and adds `0 * x ≈ 0` and `x * 0 ≈ 0` |
| `Ring` extends `Semiring`, `AddCommGroup` | `Ring` extends `Semiring`, `Neg` |
| `CommRing` extends `Ring`, `CommMonoid` | `CommRing` extends `Ring` |
| `PartialOrder`, `LinearOrder`, apart from any ring | `Order` |
| `IsStrictOrderedRing`: only the laws that join `+`, `*` and the order | four laws in `OrderedRing` |
| `Field`, with `0⁻¹ = 0` | `OrderedField`, where an inverse takes a proof |
| Everything is about `=` | Every class has its own `≈` |

Three things differ for a reason. Lean has `≈` nowhere, because it has quotients. Its
order is decidable by classical logic, and ours has `lt_split`. And Lean has versions of
a ring without a one, without associativity, and so on, twelve in all. We have no type
that needs one.

Lean also proves what follows from other laws once. In a `Ring`, `0 * x ≈ 0` follows,
and in a `CommRing` so do `x * 1 ≈ x` and one side of `Distrib`. A class could give
defaults for them. Then the literal for `Rat` has four laws fewer.
