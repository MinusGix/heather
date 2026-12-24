# Division: `x⁻¹`, `x / y`, and `positivity`

Status: built 2026-12-24. `lib/std/algebra/field.hthr` declares it, the tactic is
`crates/elab-v2-arena/src/tactics/positivity.rs`, and `crates/k1-cli/tests/division.hthr`
and `division.rs` have the examples and refusals. The library uses it once `lib/std/analysis`
is rewritten ([issue](../../issues/k1-math-notation.md)). The trial that this rests on is on
the branch `claude/design-division`.

## In short

- `x⁻¹` is the inverse of the class, `K.inv(x, h)`, and `h` is found. `x / y` is
  `x * y⁻¹`, as `x - y` is `x + -y`. Neither has a value at zero.
- `positivity` finds `h`. It works out on which side of zero a number is, from how the number
  is made. It also proves `0 < x`, `0 <= x`, `x < 0` and `x <= 0`.
- What it knows about operations are theorems of the library. `register positivity name;`
  adds one.
- `ring` knows that `x * x⁻¹ ≈ 1`, and `linarith` knows that `x / 2` is half of `x`.
- `rw` works inside `x⁻¹` and finds the proof for the new number.
- Several proofs in scope are no error for `x⁻¹`. The oldest facts that are enough are used,
  so what a proof finds out later changes nothing.

The theorem `small_factor`, before and after:

```
theorem small_factor({ c, e: K }, hc: 0 <= c, he: 0 < e): ∃ v: K, 0 < v ∧ c * v <= e {
    have pos: 0 < c + 1 := K.add_one_pos(hc);
    let v := e * K.inv(c + 1, Inr(pos));
    have pv: 0 < v := K.mul_pos(he, K.inv_pos(pos));
    have total: (c + 1) * v ≈ e := by ring(K.mul_inv(c + 1, Inr(pos)));
    ⟨v, pv, by linarith⟩
}
```

```
theorem small_factor(c, e: K, hc: 0 <= c, he: 0 < e): ∃ v: K, 0 < v ∧ c * v <= e {
    let v := e / (c + 1);
    have pv: 0 < v := by positivity;
    have total: (c + 1) * v ≈ e := by ring;
    ⟨v, pv, by linarith⟩
}
```

## What it stands for

The class says what `⁻¹` means, and which tactic finds the proof:

```
class OrderedField<A> extends OrderedRing<A> {
    inv as ⁻¹(x: A, h: x < 0 ∨ 0 < x := by positivity): A,
    mul_inv: ∀ x: A, ∀ h: x < 0 ∨ 0 < x, x * inv(x, h) ≈ 1,
}
```

A field of a class can have a signature like a function. `inv(x: A, h: P := by t): A` has the
type `∀ x: A, P → A`, and a call that leaves out `h` runs the tactic `t` at the call. So a field
without an order can name another tactic. A default has to be a tactic by its name alone.

`x / y` has no field, no definition and no lemmas. A law such as `(a + b) / c ≈ a / c + b / c`
is `by ring`. `Nat` keeps its own `/`.

**In a statement.** The proof is looked for where the `⁻¹` stands, with what is in scope
there, as `xs[i]` does with `omega`. So a hypothesis has to come before the `⁻¹` that needs it.

```
theorem fractions(a, b, x, y: K, hx: 0 < x, hy: 0 < y): a / x + b / y ≈ (a * y + b * x) / (x * y) { by ring }
theorem everywhere(f, g: K → K, apart: ∀ x: K, g(x) < 0 ∨ 0 < g(x)): ∀ x: K, f(x) / g(x) * g(x) ≈ f(x) { λ x => by ring }
```

To give the proof yourself, write `K.inv(x, h)`. `K.inv(x)` finds it, like `x⁻¹`.

**No value at zero.** Lean says `0⁻¹ = 0`. That was decided against on 2026-11-06. For real
numbers it isn't possible anyway: nothing decides whether one is zero, and `cinv` in
`lib/std/num/creal.hthr` computes with the distance from zero that the proof contains.

## Which proof

The proof is a part of the value. For any `K`, `K.inv(x, h)` and `K.inv(x, g)` are two terms,
and always the same number up to `≈`:

```
theorem inv_congr({ x, y: K }, { hx: x < 0 ∨ 0 < x }, { hy: y < 0 ∨ 0 < y }, same: x ≈ y): K.inv(x, hx) ≈ K.inv(y, hy)
```

An error whenever two proofs fit would be a bad rule, since facts pile up in a proof. Here the
statement is fine, and it would stop at the third line because of the second:

```
theorem stable<K: OrderedField>(P: K → Sort, c: K, h: c < 1, p: P((1 - c)⁻¹)): P((1 - c)⁻¹) {
    have pos: 0 < 1 - c := by linarith;
    have same: P((1 - c)⁻¹) := p;
    same
}
```

Taking the nearest fact would make another term of the third line than of the statement.

**The rule.** `positivity` uses the oldest facts that are enough, and searches them in the same
order each time. Above, `h` is enough, so `pos` is as if it weren't there, and all three
`(1 - c)⁻¹` are one term. The same holds for every function that takes a proof from scope
([rule 4](proofs-from-scope-design.md)).

**Where it still differs.** In these cases `by ring` closes the gap:

- **Your own proof.** `P(K.inv(x, Inr(i)))` and `P(x⁻¹)` differ if `x⁻¹` found `h`. The message
  shows it: `expected: P(K.inv(x, @Inr(x < 0, 0 < x, h)))`.
- **Two files that import rules in a different order.** Rules are tried in the order in which
  they were declared, imports first. So a rule that a file adds never changes what an imported
  `x⁻¹` means in it. Two rules about one operation, from files that don't import each other,
  can still come in either order. No such pair is in the library.
- **Another tactic.** `omega` uses all it finds in scope. A class that names it for its
  operator can get two terms where a fact was added in between.

`x⁻¹` is printed without its proof, unless the proof is all that differs.

## `positivity`

It proves `0 < x`, `x < 0`, `0 <= x`, `x <= 0`, and `x < 0 ∨ 0 < x`. For a number it looks for

1. **a fact in scope** about just this number. It looks through `∧` and through names such as
   `Bound(y, m)`, reads `¬(x < 0)` as `0 <= x`, and uses `∀ x: K, g(x) < 0 ∨ 0 < g(x)` for
   `g(y)`;
2. **a registered theorem** about the operation that made the number, and then asks the same
   about the parts. A condition that isn't about a sign has to be in scope, or be proved by
   `omega`.

Then it tries whether older facts are enough with `linarith`, for the parts that no theorem
settles. This is how `c < 1` gives `0 < 1 - c`.

### One program through all of it

From `sequence.hthr`, with `first: Bound(f(x) - x, d)` and `small: c < 1`:

```
let w := d / (1 - c);
have total: c * w + d ≈ w := by ring;
have hw: 0 <= w := by positivity;
```

- **`/`** becomes `d * (1 - c)⁻¹`, and `⁻¹` asks for `1 - c < 0 ∨ 0 < 1 - c`.
- **`positivity`** has no fact about `1 - c`. The theorems about `+` would need `0 <= -c`, and
  nothing says that. `linarith` gets `0 < 1 - c` from `small`.
- **`ring`** meets the unknown `(1 - c)⁻¹`, and adds `(1 - c) * (1 - c)⁻¹ ≈ 1` to what it
  may use. That is all `total` needs.
- **`positivity`** again, for `0 <= d * (1 - c)⁻¹`. A product of nonnegatives is nonnegative
  (`mul_nonneg`). `0 <= d` is inside `first`. `0 < (1 - c)⁻¹` is `inv_pos`, which asks for
  `0 < 1 - c`, and `linarith` has that.

Without `small` it is refused at the first line, `nothing here says that `1 - c` is above or
below 0`.

### What a library adds

A rule is a theorem, or a law of a class, that ends in one of the five claims:

```
theorem inv_pos({ x: K }, { h: x < 0 ∨ 0 < x }, hx: 0 < x): 0 < K.inv(x, h) { … }
register positivity OrderedField::inv_pos;
```

The library's rules cover numbers, `+`, `*`, `-x`, `x * x`, `x⁻¹`, `x ^ n` and `K.of_nat`.
Nothing about these is built into the tactic. A rule can be about your own function, also where
no search would find the reason:

```
fn size<K: OrderedField>(x: K) → K { x * x - x + 1 }
theorem size_pos<K: OrderedField>({ x: K }): 0 < size(x) {
    have h: 0 <= (x - 1 / 2) * (x - 1 / 2) := by positivity;
    by linarith
}
register positivity size_pos;
fn over_size<K: OrderedField>(x: K) → K { x / size(x) }
```

`register` refuses a theorem that could make the search run forever, or that is about every
number:

```
error: `worse` can't be a rule of `positivity`: it asks for the sign of something that isn't a part of the number it is about
error: `any` can't be a rule of `positivity`: it is about any number, and not about an operation
```

### What it refuses

It names the part that it knows too little about, and not the whole number:

```
error: nothing here says that `b` is above or below 0, only that it is not below 0
fn f<K: OrderedField>(a, b, c: K, ha: 0 < a, hb: 0 <= b) → K { c / (a * b) }
                                                                    ^^^^^^^
```

| Written | Message |
|---|---|
| `x / y`, nothing known | `` nothing here says that `y` is above or below 0 `` |
| `x / y` with `h: ¬(y ≈ 0)` | the same. In a constructive field that isn't enough |
| `x / 0` | `this is 0, and 0 has no inverse` |
| `1 / K.of_nat(n)` | `` nothing here proves `0 < n` `` |
| `0 < (x - y) / x` with `x < y` | `` it is the other way around: `(x - y) / x` is below 0 `` |
| `x <= y` | `` … and this is `x <= y`. Try `linarith` `` |
| `x⁻¹` in an ordered ring | `` no class gives `⁻¹` a meaning for `K` `` |

It doesn't look into the fields of a struct. With `hf: Contraction(f, c)`, `hf.nonneg` has to be
named, as for `linarith`.

### `linarith` beside it

`linarith` adds facts up and sees a product as one unknown. `positivity` multiplies and never adds
two facts. `0 < e / (c + 1)` is for `positivity`, and `x <= y` is for `linarith`. `positivity` calls
`linarith` for parts, and not the other way around: when `linarith` needs `0 <= x * y`, write a
`have … := by positivity` before it.

## `ring`, `linarith` and `rw`

`ring` adds `x * x⁻¹ ≈ 1` for each inverse it meets, also for one inside another. This goes for
`x⁻¹⁻¹ ≈ x`, for fractions, and for two inverses of a number with different proofs.

`linarith` reads `x / n` for a number `n` as a fraction of `x`:

```
theorem shares({ x, y, z, e: K }, h: x < e / 2 / 2, g: y < e / 4, i: z < e / 2): x + y + z < e { by linarith }
```

`rw(same)` with `same: x ≈ y` or `x = y` turns `z / x` into `z / y`. That needs a proof about `y`,
which `positivity` finds, as it would for a `z / y` that you write. The step itself is `inv_congr`,
which is registered with `rw`. It can go wrong in two ways:

```
rw can't change `x` to `y`: nothing here says that `y` is above or below 0
rw can't change `f(x)` to `y` here: `hf` in the goal is about `f(x)`. With a new proof the value is only `≈` the old one, …
```

The second is about a goal such as `(f(x))⁻¹ = 1`. The proof is a part of the term, so with
another proof it is another term. State such a goal with `≈`.

## What becomes of the rest

This is for the rewrite of `lib/std/algebra` and `lib/std/analysis`.

- **`half`** goes, with `half_pos`, `half_add_half` and `quarter`. The first is `e / 2`, the next
  two are `by positivity` and nothing at all, and a quarter is `e / 4`.
- **`Reciprocal`** stays next to `Bounded`. In `λ x => f(x) / g(x)`, `g` must be apart from zero
  everywhere. `Reciprocal(d, g, r)` says less: `r` is `1 / g` on `d`, and anything elsewhere.
- **The quotient rule** stays for that case, and gets the usual form, `Deriv::div`, beside it.

## What a division costs

**For the checker.** The proof is part of the term, so each mention of `e / 4` carries a proof of
`0 < 4`. That is one step for any number ([numerals](class-notation-design.md)). The small kernel
doesn't share what it has checked, and in the trial it needed sixteen times as many steps with
`1 + 1 + 1 + 1` as with `K.of_nat(4)`, which is what the numeral stands for.

**For `positivity`.** In the trial, checking `lib/std/analysis` took a fifth longer. The reasons were
in the tactic: it instantiated all rules for each `⁻¹`, and to find the oldest facts it repeated
the search with less and less of the context, with every rule each time. Now it only instantiates
rules about the operations that occur, tries only those whose claim can fit, and one search
without `linarith` finds the least by itself. On sixty theorems with 480 divisions and signs this
went from 8.3 to 1.7 seconds. The cost grows with the number of operations, and
`crates/k1-bench` watches it (`signs in a sum`).

## Not done

- Real numbers. `CReal` has `cinv`, but no instance of `OrderedField` yet.
- A field without an order, such as the complex numbers.
- Rules for `|x|` and `max`. `K.max(x, a)` is positive where `a` is, and that would be a rule.
- `f / g` for functions. It needs `∀ x, g(x)` apart from zero.

## Decided by Minus, 2026-12-23

1. `x / y` is `x * y⁻¹`, and not a function of its own.
2. `x⁻¹` may pick a proof when several fit, and so may every other function: the oldest facts
   that are enough.
3. One tactic for signs and for apartness. Its name is `positivity`.
4. `register positivity name;` for theorems, and nothing built in.
5. `ring` and `linarith` know inverses without being told.
6. `x < 0 ∨ 0 < x` is written out, and has no name of its own.
7. `half` goes.
8. `Reciprocal` for a part of the numbers and `Deriv::div` for all, and no derivatives of
   functions that take a proof.
9. A class names the tactic of its operator.
