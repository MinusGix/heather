# Numerals, powers, sums and `|x|` for any class

Status: built on 2026-12-23, after Minus [decided](#decided) on it. [How it is
built](#how-it-is-built) comes first. The rest is the design with its reasons, and "the
prototype" in it is the branch `claude/design-notation`. Issue:
[k1-math-notation](../../issues/k1-math-notation.md).

In five lines, for a class `K` that is at least a `Semiring`:

- `2` is `K.of_nat(2)`, and every class says itself how it makes a number.
- `x ^ n` is `K.pow(x, n)`. The exponent is always a `Nat`.
- `∑ i < n, f(i)` is `K.sum(n, f)`, and `∏` is `K.prod`.
- `|x| <= e` is `Bound(x, e)`, which is `-e <= x ∧ x <= e`.
- `m + 1` as a pattern is `Succ(m)`.

In each case the symbol **is** the function that the library already has. There is
no second operation, and no theorem that says the two are equal.

The accepted examples are in `crates/k1-cli/tests/notation.hthr`, and the refusals with
their messages in `notation.rs` beside it.

## How it is built

**One mechanism for numerals.** A class says `as 2` beside the function from `Nat` that makes
its numbers. Two classes do: `Semiring` with `of_nat as 2`, and `Operator::Literal`, which the
words had already, with `literal as 2`. A written `300` looks for an instance of either, as
`x + y` does for `as +`, and is that function used at `300`. A type can have both, as
`BitVec(8)` has. They have to give the same function there, and otherwise the numeral is refused
with "two meanings".

`Operator::Literal` still has one thing of its own, the `limit`. If the type has an instance of it,
the number is compared with the limit first. So the message about 300 in a `BitVec(8)` is the
same whether the numeral came from a program or from a ring. A class can't say this: in
a ring of bytes 300 is a perfectly good number, namely 44, and only the reader is surprised.
`0` and `1` have their own `as 0` and `as 1`.

**A symbol belongs to a function by `as`.** The library says

```
fn pow as ^<K: Semiring>(x: K, n: Nat) → K { … }
fn sum as ∑<K: Semiring>(n: Nat, f: Nat → K) → K { … }
fn prod as ∏<K: Semiring>(n: Nat, f: Nat → K) → K { … }
fn Bound as |_| <=<K: OrderedRing>(x, e: K) → Sort { … }
fn pow as ^(a, n: Nat) → Nat { … }        // in std::num::nat
```

and the elaborator knows none of these names. Another library can have its own power for its
own type, and it needs an import like any other name. Several functions can have one
symbol, and the type decides. A function about one type comes before one about a class, which
is how `2 ^ 10` in `Nat` is `Nat`'s own. Two functions about classes that both fit are an error.
These four symbols are the only ones, and each takes two values.

**`ℕ`** is a builtin name of the same type as `Nat`. The formatter keeps the one that was written.
`Nat::add_comm` has no second spelling. See [below](#ℕ-ℤ-and-ℚ) for what goals should print.

**`(0: K)`** prints as it is written. Goals showed `({ let _ = K.zero; K.zero })`, which mattered
little until a message told people to write it.

**`ring` with numbers that compute.** In `Int` and in words, `ring` took `OfNat(1)` for an unknown, so
`(x + 1) ^ 2 = x ^ 2 + 2 * x + 1` failed there and passed in `Rat`. It now compares with the ring's
own `0` and `1` first.

**`⊕`** groups to the left, as in Lean, where the generated files of `lib/x86` come from. `^` had grouped
to the right, so `x ^ y ^ z` in a few of them was read differently from its source.
`scripts/rattle-import` writes `⊕` now.

### ℕ, ℤ and ℚ

Recommendations, not decided:

- **Goals keep printing `Nat`**, whatever was written. A goal is made from terms, which don't say how
  they were spelled, and two spellings in the output would suggest two types. If the library is
  converted to `ℕ` one day, the printer changes in the same commit.
- **`ℤ` and `ℚ` should not be builtins.** `Nat` is a type of the kernel, but `Int` and `Rat` are declared in
  the library. The declaration should give the symbol, as `fn pow as ^` does: `inductive Int as ℤ`.
  That is a small addition to what is here. I would make it when somebody wants to write them, and
  not before, since each is one more way to write a thing.

## What it looks like

These are lines of the library, before and after. All of them are checked. The commit
"Try the notation on the algebra and analysis libraries" has the rest: a script put the new notation into 24 files of
`lib/std/algebra` and `lib/std/analysis`, and **no proof had to change**.

The definition of a derivative:

```
∀ e: K, 0 < e → Nearby(d, λ x y h => Bound(f(y) - f(x) - p(x) * (y - x), e * h))
∀ e: K, 0 < e → Nearby(d, λ x y h => |f(y) - f(x) - p(x) * (y - x)| <= e * h)
```

The derivative of a polynomial:

```
Deriv(d, λ x => K.sum(n, λ i => c(i) * K.pow(x, i)), λ x => K.sum(n, λ i => c(i) * pow_slope(x, i)))
Deriv(d, λ x => ∑ i < n, c(i) * x ^ i, λ x => ∑ i < n, c(i) * pow_slope(x, i))
```

A power of two, in `halves.hthr`:

```
theorem of_nat_lt_two_pow<K: OrderedField>(n: Nat): K.of_nat(n) + 1 <= K.pow(1 + 1, n)
theorem of_nat_lt_two_pow<K: OrderedField>(n: Nat): K.of_nat(n) + 1 <= 2 ^ n
```

Three quarters, in `closed_interval.hthr`:

```
hc: c + c + c + c ≈ 1 + 1 + 1
hc: 4 * c ≈ 3
```

A sum of squares, in `difference.hthr`, with its proof:

```
K.of_nat(6) * K.sum(n, λ k => K.of_nat(k) * K.of_nat(k)) ≈ …
    match n { 0 => by ring, Succ(m) with (ih) => by ring(ih) }

6 * ∑ k < n, K.of_nat(k) * K.of_nat(k) ≈ …
    match n { 0 => by ring, m + 1 with (ih) => by ring(ih) }
```

## Numerals

### What `2` is

Today `2` is always a `Nat`. So `x + x ≈ 2 * x` fails, even in `Rat` and `Int`:
"expected `K`, found `Nat`".

`Semiring` gets the map from `Nat` as a field, with two laws:

```
class Semiring<A> extends … {
    …
    of_nat as 2: Nat → A,
    of_nat_zero: of_nat(0) ≈ 0,
    of_nat_succ: ∀ n: Nat, of_nat(Succ(n)) ≈ of_nat(n) + 1,
}
```

`as 2` is how the class declares the numerals from 2 up, as `zero as 0` and `add as +`
already do for theirs. `0` and `1` stay what they are. So `2` in `K` is
`K.of_nat(2)`, one function applied to one compact number, whatever the size.

Each instance says how it makes a number: `Int` gives `OfNat(n)`, `Rat` gives `n / 1`,
`BitVec(w)` gives the word, and `Nat` gives `n` itself.

### One program, step by step

```
theorem less_than_double<K: OrderedField>(x: K, h: 0 < x): x < 2 * x { by linarith }
theorem less_than_double_rat(x: Rat, h: 0 < x): x < 2 * x { less_than_double(x, h) }
```

1. In `2 * x` the left side is only a number, so `x` is read first. Its type is `K`.
2. `2` is then read as a `K`. The classes of `K` in scope are searched for `as 2`, which
   `OrderedField` has from `Semiring`. The result is `K.of_nat(2)`.
3. `linarith` reads `K.of_nat(2)` as the constant 2 and looks for a sum of facts that gives
   `x < 2 * x`. It finds `0 < x`, once.
4. In the second theorem `K` becomes `Rat`. The statement that comes out has
   `Rat::of_nat(2)`, and so has the `2` that was written there. They are the same term,
   so the theorem applies directly, with no conversion.
5. Goals print `2`, where the type can be read off the rest.

### Why a field, and not `1 + 1 + …`

Before this, `of_nat` was a function defined from `0`, `1` and `+`. I tried both.

| | Defined as `1 + … + 1` | A field of the class |
|---|---|---|
| `2 * 1000000 ≈ 2000000` in `Rat`, by computing | the kernel runs out of steps from 100,000 on | immediate |
| `K.of_nat(10000)` compared with `K.of_nat(10001)` | the kernel reaches its nesting limit | immediate |
| `2` from a general theorem, and `2` in `Rat` | differ, and need a theorem | the same term |
| `of_nat(n + 1)` against `of_nat(n) + 1` | equal by computing | equal by a law, which `ring` applies itself |
| A new instance | nothing to write | one function and two short proofs |

Three theorems existed only to repair the third row (`Rat::of_nat_eq`,
`BitVec::of_nat_eq` and `Nat::of_nat_eq`). They are gone. The fourth row is the price:
`Refl()` no longer proves `K.of_nat(Succ(n)) ≈ K.of_nat(n) + 1` in an unknown `K`. Five
library files needed small edits for it.

A third way would define `of_nat` by doubling, so that a million takes twenty additions. I
did not build it. The terms would still be different from those of `Rat`, which
is the row that matters most in use.

### When a numeral is still a `Nat`

**The place decides, then the other operand, and otherwise it is a `Nat`.**

| Written | `2` is | Because |
|---|---|---|
| `2 * x`, `x <= 2` | a `K` | the other operand is |
| `(2: K)`, `half(2)` | a `K` | that type is expected |
| `K.pow(x, 2)`, `x ^ 2` | a `Nat` | the exponent is one |
| `∑ i < 2, f(i)` | a `Nat` | a range counts |
| `2 + 2 = 4` | a `Nat` | nothing else is said |

The last row has a trap. Before, this was accepted:

```
theorem two_pos<K: OrderedField>: 0 < 2 { by linarith }
```

It says nothing about `K`. It is a fact about `Nat`. So it is refused:

```
error: nothing here says whether these numbers are in `K` or in `Nat`. Write `(0: K)` or `(0: Nat)`
theorem two_pos<K: OrderedField>: 0 < 2 { by linarith }
                                  ^
```

It refuses only where both readings are possible: a comparison with `<` or `<=`, only
numerals on both sides, and a class in scope that has numbers and that relation. `1 <= 2 ^ n`
is refused too, since only the exponent is known to be a `Nat`. In a theorem about
natural numbers alone, `0 < 2` stays as it is.
**No statement in `lib/std` is refused**, so the rule costs nothing today. It covers `<` and
`<=` only, not `≈` between numerals.

Other refusals:

```
x < 2, for K: Order          `K` has no number 2: that takes an instance of `Semiring`
x + 300, in BitVec(8)        300 is too large for `BitVec(8)`: the largest is 255
2 * x, in BitVec(n)          whether 2 fits in `BitVec(n)` depends on the size, which isn't known here.
                             Say how to make it, as in `BitVec::ofNat(2)`
```

The two about words come from the limit of [`Operator::Literal`](#how-it-is-built).

## The `2` in `e / 2`

Division belongs to the session on `x⁻¹` and `x / y`. This is what it can rely on.

- `2` in `e / 2` is `K.of_nat(2)`, because the other operand is a `K`.
- `0 < 2` has a proof of one step, whatever the number: `K.of_nat_succ_pos(1)`, and
  `K.of_nat_succ_pos(999999)` for a million. Checked.
- `by linarith` proves `(0: K) < 2` too, and `(0: K) < 1000000`. To get the second, a
  fact is now multiplied in one step instead of being added to itself.
- A function with `h: 0 < y := by linarith` finds the proof for `over(e, 2)`. Checked.

**Recommendation for that session.** For a numeral, always use the
`of_nat_succ_pos` proof. `linarith` builds a larger proof that depends on what is in
scope. In my test, `over(e, 2) + over(e, 2) ≈ e` failed by
`ring(K.mul_inv(2, …))`, because two proofs of `0 < 2` stood in the two places. For the
same reason `ring` should add `y * y⁻¹ ≈ 1` itself for each inverse that it meets. Then
`e / 2 + e / 2 ≈ e` would be `by ring`. I have not built that.

## Powers

`x ^ n` is `K.pow(x, n)`. On `Nat` it is `pow(x, n)` from `std::num::nat`, so `2 ^ 10 = 1024`
is `Refl()`. `-x ^ 2` is `-(x ^ 2)`, and `x ^ m ^ n` is `x ^ (m ^ n)`.

```
theorem square<K: CommRing>(x, y: K): (x + y) ^ 2 ≈ x ^ 2 + 2 * x * y + y ^ 2 { by ring }
```

`x` is read first and has type `K`. `2` is read as a `Nat`, because an exponent is one. The
instance of `Semiring` for `K` is found as for any call, and the result is
`Semiring::pow(x, 2)` over `K`. `ring` opens the definition, since the exponent is a number,
and compares two polynomials.

Refused:

```
error: `^` needs a type with an instance of `Semiring`, and `K` has none here
theorem e1<K: Order>(x: K): x ^ 2 ≈ x { by ring }
                            ^^^^^
```

**Which class owns it.** `pow` is a function defined once from `1` and `*`, and not a
field, so there is nothing for an instance to get wrong. It uses only `MulMonoid`. I left it
in `Semiring`, where it is, and would move it down when something that has only `*`
needs it. `sum` could move to `AddCommMonoid` in the same way.

**Exclusive or.** On words, `^` meant exclusive or after the move to K1. But words are also a `CommRing`,
so `x ^ 2` in a theorem about every ring means a power. When that theorem was used on a word, the
goal printed `x ^ 2`, and reading it back would have given the exclusive or. One symbol should not do
both. Exclusive or is `⊕`, as Minus decided on 2026-11-12
([fixed-width integers](../library/fixed-width-integers-design.md)), and `^` is a power on words too.

**A changed name.** `CommRing::pow_add` was the binomial theorem, while `Nat::pow_add` is
`a ^ (b + c)`. The binomial theorem is now `add_pow`, and `pow_add` is the law of
exponents in both places.

## Sums and products

`∑ i < n, f(i)` is `K.sum(n, λ i => f(i))`. The class comes from the type of the body.

```
theorem gauss<K: CommRing>(n: Nat): 2 * (∑ i <= n, K.of_nat(i)) ≈ K.of_nat(n) * (K.of_nat(n) + 1) {
    match n {
        0 => by ring,
        m + 1 with (ih) => by ring(ih),
    }
}
```

1. `i <= n` is `i < Succ(n)`, and `i` is a `Nat`.
2. The body `K.of_nat(i)` is a `K`, so this is `K.sum(Succ(n), λ i => K.of_nat(i))`.
3. In the second arm, `ring` opens one step of the sum, uses `ih`, and turns
   `K.of_nat(Succ(m))` into `K.of_nat(m) + 1` by the law of the class.

**How far the body reaches.** It takes `+` and `*` and stops at `≈`, `=`, `<=` and `,`. So
`∑ i < n, f(i) ≈ F(n)` needs no parentheses, and `(∑ i < n, f(i)) + x` does.

**Two types.** A class gives `*` a meaning for two values of one type. A function can have it for the types that its values name:

```text
fn Matrix::mul as *<K: Semiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>) → Matrix<m, p, K> { … }
fn Matrix::scale as *<K: Semiring>({ m, n: ℕ }, c: K, A: Matrix<m, n, K>) → Matrix<m, n, K> { … }
fn Matrix::transpose as ᵀ<K>({ m, n: ℕ }, A: Matrix<m, n, K>) → Matrix<n, m, K> { … }
```

Then `(A * B)ᵀ ≈ Bᵀ * Aᵀ` and `2 * A` can be written, and goals show them. Such a function comes before the class, so `A * B` is `Matrix::mul(A, B)` for square matrices too,
and a theorem about all sizes fits. At least one of the two parameters has to name a type, or the function would be about everything. Where two functions fit, the one that names more
types is meant (`Matrix::mul` before `Matrix::scale`), and otherwise it is an error. An import doesn't change what a product means: a function that isn't from where the types are has to be
[the same](../../crates/k1-modules/README.md#names) as the other functions that fit, and as what the class says. Only `*` has this so far. `A[i, j]` is `A[(i, j)]`, an instance of `Operator::Index` for `Pair<ℕ, ℕ>`.
The code is in `crates/elab-v2-arena/src/two_types.rs`, and the tests are in `crates/k1-cli/tests/matrices.hthr`.

**The body knows the range.** A proof that is looked for in `f(i)` can use `i < n`, as for `x[i]`. It is only used to check. The function
stays one of all numbers, so every theorem about sums fits. If the proof ends up in the term, as with `xs[i]` for a list, this is refused, and the
message says to write `if i < len(xs) { … } else { 0 }`.

**Ranges.** The previous library used `∑` and `∏` 547 times. Of the 543 that I could read,
**every one started at 0 and used `<`**. So I propose `i < n` and `i <= n`, and nothing else
until a proof needs it:

- `∑ a <= i < b, f(i)` would be `K.sum(b - a, λ j => f(a + j))`. The current library
  has one sum of that shape, written with the shift. Not built.
- A sum over a list could be written `∑ x ∈ xs, f(x)`. `sum_map(xs, f)` does it today,
  for `Nat` only. I did not count how often a class would need it. Not built.

Refused, for `K: Order`: "`∑` needs a type with an instance of `Semiring`, and `K` has none here".

`K.sum(n, f)` stays the way to pass a function that has a name. Theorems keep names
such as `K.sum_add`.

## `m + 1`

**As a pattern** it is `Succ(m)`, and `m + 2` is `Succ(Succ(m))`. The number is
at most 64. `1 + m` is refused, with a message that says how to write it.

**As an expression** it is still a sum. `+` on `Nat` works through its left side, so
`m + 1` does not compute to `Succ(m)`, and `Refl()` fails for `m + 1 = Succ(m)`. After
matching on `m + 1`, a goal therefore shows `Succ(m)`, and somebody who writes `m + 1` in the
arm gets a different term. That is confusing right next to the new pattern.

I tried reading `m + 1` as `Succ(m)` everywhere, on a copy of the library. Eleven
declarations had broken when I stopped: `rev_len`, `len_range_from`, `succ_double`,
`inv_pow2_half`, `inv_succ_cancel`, `two_add_ofNat`, `half_pow`, `modulusSucc`,
`collection_list_push`, `uf_snoc_len` and `Vec::snoc`. All are old-style proofs that spell
out the steps of a sum. **The count is not complete**: the files that depend on the last two
were not reached. I recommend doing it, as a round of its own.

## `|x|`

### `|x| <= e` is `Bound(x, e)`

Yes, it can simply mean that, and no class needs an absolute value for it.

```
theorem triangle<K: OrderedRing>(x, y, a, b: K, hx: |x| <= a, hy: |y| <= b): |x + y| <= a + b { by linarith }
```

1. The parser sees `|`, a term, `|` and then `<=`. A lambda never has `<=` there.
2. `x` and `a` are read as two sides of a comparison, so `|x| <= 2` has its `2` in `K`.
3. The result is `Bound(x, a)`. `linarith` opens it to `-a <= x` and `x <= a`, as it did
   before.

So **this part does not have to wait for the old lambdas to go.** `|x| e` still parses as a
lambda and `|x| <= e` as a bound, in one file. The libraries still have both, and check.

`calc { |x| <= a := h, <= b := g }` works after two instances of `Trans` in `bound.hthr`.

### `|x|` alone

It has no meaning, because finding the size of `x` means deciding its sign, and a constructive
field can't. Refused:

```
error: `|x|` alone has no meaning here. `|x| <= e` says that `-e <= x` and `x <= e`
theorem alone<K: OrderedRing>(x: K, h: 2 * |x| <= 2): |x| <= 1 { by linarith }
```

Where a type has a `max`, `|x|` could be `K.max(x, -x)`. Two theorems, both checked, show
that this would agree with `|x| <= e`:

```
|x| <= e ↔ K.max(x, -x) <= e        for K: OrderedRing + Max
|x| <= e ↔ rabs(x) <= e             for Rat
```

What must happen first: `|x| e` has to stop being a lambda, because `f(|x| - 1)` can be
read both ways. That is [one-spelling-pass](../../issues/one-spelling-pass.md). I
recommend leaving `|x|` alone refused until then. When it comes, `|x| <= e` should keep
meaning `Bound(x, e)` in every type, so that one statement has one meaning.

`|x| < e` would be `-e < x ∧ x < e`. The library has 11 places for it, so it can come
later. It is not built, and gives a parse error, as does `|x| <= |y|`. There
`<` can't get a better message yet, since `|x| <a, b>` is still a lambda in the old spelling.

## What `ring` and `linarith` learn

| | `ring` | `linarith` |
|---|---|---|
| Numerals of any size | done | done, in one step per fact |
| `K.of_nat(m + 1)`, `K.of_nat(m + n)`, `K.of_nat(mul(m, n))` | done | done |
| `x ^ 2`, `x ^ 200` | done | done |
| `x ^ (m + n)`, `x ^ (m + 1)`, `x ^ mul(2, m)` | done | done |
| `x ^ 5000 ≈ x ^ 4999 * x` | fails: "elaboration exceeded its limit" | not tried |
| `(x ^ m) ^ n ≈ x ^ mul(m, n)`, `(x * y) ^ n` | to do | to do |
| `K.of_nat(m * n)` with `Nat`'s own `*` | done | done |
| One step of a sum, `Succ(m)` | done | done |
| The inverse law for each inverse | to do, with division | to do |
| `\|x\| <= e` | not an equation | done |

**How it works.** The instances of `RingExpr::Reads` in `std::tactic::arith::ring` say how a
term is read, one for each operation. `x ^ (m + n)` is read as the product of `x ^ m` and
`x ^ n`, because `RingExpr::reads_pow_add` says so and proves it. A file can declare more of
them. The kernel's part of `ring` didn't change.

**What is missing** needs a change to that part. `RingExpr` should get a power of its own,
with exponents that are themselves sums of unknowns. That would cover the "to do" rows on
powers, and `x ^ 5000` as well.

`f(2) ≈ f(1 + 1)` stays unproved by `ring`. It never looks inside a function.

## What to build first

I counted uses in `lib/std` at the start of the round, without comments.

| Step | Real uses today | Notes |
|---|---|---|
| 1. Numerals, and the refusal | `K.of_nat(` 73, `1 + 1` 15, all of `Rat` and `Int` | Few lines, but division, `e / 2` and `4 * c` wait for it. The prototype is close to what I would keep |
| 2. `x ^ n` | `pow(` on `Nat` 715 in 47 files, 586 of them `pow(2, …)`; `K.pow(` 47; `x * x` 40 | The largest gain by far. Words need `⊕` back first |
| 3. `m + 1` as a pattern | about 1,290 `Succ(…)` patterns | Small in the parser. Then `m + 1` as an expression |
| 4. `\|x\| <= e` | `Bound(` 93 in 12 files; `rabs`, `abs` or `cabs` left of `<=` 248 | The first group is done on the branch. The second needs the theorem with `rabs` |
| 5. `∑` and `∏` | `K.sum(` 53, `rangeFold(` 72 | The previous library had 547 |
| 6. `RingExpr` with powers | | When a proof needs an exponent that `ring` can't read |
| 7. `\|x\|` alone | about 600 `rabs(x)` as an argument or inside a term | After the lambdas |

Only the 24 files of algebra and analysis were converted. The `Nat` powers were not, so that a
`2 ^ n` in those 47 files works everywhere is an assumption.

## Where this goes against older documents

- [Algebra hierarchy](../library/algebra-hierarchy-design.md) says that the map from the integers
  is defined from `0`, `1`, `+` and `-`, and is not a field. Here the map from `Nat` is a
  field, for the reasons in [the table](#why-a-field-and-not-1--1--). The map from `Int`
  is still defined.
- [Carrier-directed numerals](carrier-directed-numerals-design.md) has a class
  `Numeral<A>` without laws, apart from the ring. A numeral that `ring` can't trust is of
  little use in a class, so here the laws come with it. Its warning about an all-number
  comparison becomes an error, and only where a class is in scope.
- The issue says that `|x|` comes after the formatter pass. That holds for `|x|` alone, not for
  `|x| <= e`.

## Where it touches the other three designs

- **Division:** the `2` and the proof of `0 < 2`, [above](#the-2-in-e--2). If `x⁻¹` is an operator
  after its operand, `x⁻¹ ^ 2` should be `(x⁻¹) ^ 2`.
- **Method calls on hypotheses:** `hx.add(hy)` for `hx: |x| <= a` should look in the namespace
  `Bound`, because that is what the statement is. If operators on functions come, `f ^ 2`
  for a function `f` needs an instance of `Semiring` for functions, and nothing here gets in
  its way.
- **Working on goals:** `rw` meets `K.pow` and `K.sum`, never a separate symbol, so a rule
  written with either spelling matches both. A tactic for bounds would read `|x| <= e` as
  `Bound`. An order tactic for a plain `Order` has no numerals.

## What I tried, and what I didn't

For the prototype: all of `lib/std` with the notation in 24 files of algebra and analysis, and the
examples. The library was converted afterwards, `std/algebra` and `std/analysis` in one round, together with
division, `rw` and method calls.

Not done:

- `a <= i < b`, sums over a list, `|x| < e`, `|x|` alone.
- The rows marked "to do" [for `ring` and `linarith`](#what-ring-and-linarith-learn).
- The tree-sitter grammar, and the page of the book on operators, which describes the previous
  toolchain.

## Decided

By Minus, 2026-12-23.

1. **Numerals come from classes.** A written `2` has no type of its own. What is around it
   decides, and the class of that type says how the number is made. There should be one
   mechanism, if a number too large for a word keeps its message. Both hold.
2. **`0 < 2` where nothing decides is an error** that asks for `(0: K)` or `(0: Nat)`.
3. **`ℕ` is a second way to write the type `Nat`.** The formatter keeps what was written,
   and the library isn't converted. How goals print it, and `ℤ` and `ℚ`, are
   [open](#ℕ-ℤ-and-ℚ).
4. **Exclusive or is `⊕`**, and `^` always means a power. The files in `lib/x86` that say
   "Translated from" are generated, so `scripts/rattle-import` changes with them.
5. **`|x| <= e` is `Bound(x, e)` in every type**, and doesn't wait for the old lambdas to go.
   `|x|` alone stays refused.
6. **Ranges are `i < n` and `i <= n`**, until a proof needs another.
7. **A symbol belongs to a function by `as`**, as in `fn pow as ^(x: K, n: Nat)`. The elaborator
   knows no names of the library for it.
8. **The binomial theorem is `add_pow`**, and `pow_add` is the law of exponents.
9. **`m + 1` as an expression becomes `Succ(m)` too**, in a round of its own and not in this one.
